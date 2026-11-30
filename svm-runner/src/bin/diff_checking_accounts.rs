//! Differential LiteSVM test: the Lean port `build/foundation_checking_accounts.so` against the
//! prebuilt Anchor program `program-examples/basics/checking-accounts/anchor/target/deploy/
//! checking_account_program.so`, both deployed under the same program id.
//!
//! The first scenario is the test of the original `test_checking_accounts.rs`; the rest probe
//! every failure path, the cross-field check ordering, duplicate-account resolution and malformed
//! input. For every scenario each build runs on a fresh LiteSVM and the outcome (success/failure,
//! error, compute units, and lamports/owner/data of every involved account) must be identical.
//!
//! Run: `cargo run --offline --release --bin diff_checking_accounts` (from `lean-svm/svm-runner`).
//! Override the binaries with `ANCHOR_CHECKING_ACCOUNTS_SO` / `LEAN_CHECKING_ACCOUNTS_SO`.

use {
    litesvm::LiteSVM,
    sha2::{Digest, Sha256},
    solana_account::Account,
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::path::PathBuf,
};

const PROGRAM_ID: Address = address!("ECWPhR3rJbaPfyNFgphnjxSEexbTArc7vxD8fnW6tgKw");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const SOL: u64 = 1_000_000_000;

fn disc() -> [u8; 8] {
    let h = Sha256::digest(b"global:check_accounts");
    h[..8].try_into().unwrap()
}

fn kp(seed: u8) -> Keypair {
    Keypair::new_from_array([seed; 32])
}

fn read_so(env: &str, default_rel: &str) -> Vec<u8> {
    let path = std::env::var(env).map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(default_rel)
    });
    std::fs::read(&path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()))
}

/// Everything observable about one scenario run.
#[derive(Debug, PartialEq, Clone)]
struct Outcome {
    ok: bool,
    err: String,
    cu: u64,
    /// `(lamports, owner, data)` of every tracked address after the run (`None` = no account).
    accounts: Vec<Option<(u64, Address, Vec<u8>)>>,
}

struct Ctx {
    svm: LiteSVM,
    fee_payer: Keypair,
}

fn ctx(so: &[u8]) -> Ctx {
    let mut svm = LiteSVM::new();
    svm.add_program(PROGRAM_ID, so).unwrap();
    let fee_payer = kp(1);
    svm.airdrop(&fee_payer.pubkey(), 5 * SOL).unwrap();
    Ctx { svm, fee_payer }
}

impl Ctx {
    /// Send `ix` with the fee payer plus `extra` signers; returns `(ok, error text, compute units)`.
    fn send(&mut self, ix: Instruction, extra: &[&Keypair]) -> (bool, String, u64) {
        let msg = Message::new(&[ix], Some(&self.fee_payer.pubkey()));
        let mut signers: Vec<&Keypair> = vec![&self.fee_payer];
        signers.extend_from_slice(extra);
        let tx = Transaction::new(&signers, msg, self.svm.latest_blockhash());
        let r = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        match r {
            Ok(m) => (true, String::new(), m.compute_units_consumed),
            Err(f) => (false, format!("{:?}", f.err), f.meta.compute_units_consumed),
        }
    }

    /// A funded account owned by `owner` (system-owned or program-owned), like the original test's
    /// `system_instruction::create_account`.
    fn fund(&mut self, acc: &Keypair, lamports: u64, owner: &Address) {
        self.svm
            .set_account(
                acc.pubkey(),
                Account { lamports, owner: *owner, ..Default::default() },
            )
            .unwrap();
    }

    fn finish(&self, r: (bool, String, u64), tracked: &[Address]) -> Outcome {
        Outcome {
            ok: r.0,
            err: r.1,
            cu: r.2,
            accounts: tracked
                .iter()
                .map(|a| self.svm.get_account(a).map(|x| (x.lamports, x.owner, x.data.clone())))
                .collect(),
        }
    }
}

/// The `check_accounts` instruction with per-slot writable/signer control.
#[allow(clippy::too_many_arguments)]
fn ix(
    payer: &Address,
    create: &Address,
    change: &Address,
    sys: &Address,
    payer_signer: bool,
    payer_writable: bool,
    create_writable: bool,
    change_writable: bool,
) -> Instruction {
    Instruction {
        program_id: PROGRAM_ID,
        accounts: vec![
            AccountMeta {
                pubkey: *payer,
                is_signer: payer_signer,
                is_writable: payer_writable,
            },
            AccountMeta {
                pubkey: *create,
                is_signer: false,
                is_writable: create_writable,
            },
            AccountMeta {
                pubkey: *change,
                is_signer: false,
                is_writable: change_writable,
            },
            AccountMeta::new_readonly(*sys, false),
        ],
        data: disc().to_vec(),
    }
}

type Scenario = fn(&[u8]) -> Outcome;

// ---- the scenario of the original test file ---------------------------------------------------

/// Original test: payer funds a program-owned `account_to_change`, `account_to_create` does not
/// exist, everything else in order. The handler must succeed and create nothing.
fn s_orig(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[c.fee_payer.pubkey(), create.pubkey(), change.pubkey()])
}

// ---- one violated check each -------------------------------------------------------------------

/// `payer` is a separate system-owned account that does not sign.
fn s_unsigned_payer(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = kp(4);
    let change = kp(2);
    let create = kp(3);
    c.fund(&payer, SOL, &SYSTEM);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&payer.pubkey(), &create.pubkey(), &change.pubkey(), &SYSTEM, false, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[payer.pubkey(), create.pubkey(), change.pubkey()])
}

/// `account_to_create` is read-only.
fn s_create_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &SYSTEM, true, true, false, true);
    let r = c.send(i, &[]);
    c.finish(r, &[create.pubkey(), change.pubkey()])
}

/// `account_to_change` is read-only.
fn s_change_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &SYSTEM, true, true, true, false);
    let r = c.send(i, &[]);
    c.finish(r, &[create.pubkey(), change.pubkey()])
}

/// `account_to_change` is system-owned, not program-owned.
fn s_change_foreign(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    c.fund(&change, SOL, &SYSTEM);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[create.pubkey(), change.pubkey()])
}

/// `account_to_change` does not exist at all (owner seen as the System Program).
fn s_change_nonexistent(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[create.pubkey(), change.pubkey()])
}

/// `system_program` slot holds an executable but wrong program (this program).
fn s_sys_wrong_program(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &PROGRAM_ID, true, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[create.pubkey(), change.pubkey()])
}

/// `system_program` slot holds a non-executable data account.
fn s_sys_data_account(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    let create = kp(3);
    let fake = kp(5);
    c.fund(&change, SOL, &PROGRAM_ID);
    c.fund(&fake, SOL, &SYSTEM);
    let i = ix(&c.fee_payer.pubkey(), &create.pubkey(), &change.pubkey(), &fake.pubkey(), true, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[create.pubkey(), change.pubkey()])
}

/// Only three accounts are passed.
fn s_three_accounts(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let mut i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    i.accounts.truncate(3);
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

// ---- cross-field check ordering (verified against the Anchor binary) ---------------------------

/// Unsigned payer AND a wrong system program: `Signer` (3010) wins over `Program<System>` (3008).
fn s_order_unsigned_and_wrongsys(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = kp(4);
    let change = kp(2);
    c.fund(&payer, SOL, &SYSTEM);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &PROGRAM_ID, false, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[payer.pubkey(), change.pubkey()])
}

/// Read-only `account_to_create` AND a wrong system program: 3008 wins over 2000.
fn s_order_create_ro_and_wrongsys(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &PROGRAM_ID, true, true, false, true);
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

/// Read-only AND foreign `account_to_change`: `mut` (2000) is checked before `owner` (2004).
fn s_order_change_ro_and_foreign(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &SYSTEM);
    let i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, false);
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

/// Foreign `account_to_change` AND a wrong system program: 3008 wins over 2004.
fn s_order_foreign_and_wrongsys(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &SYSTEM);
    let i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &PROGRAM_ID, true, true, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

// ---- accepted variations ----------------------------------------------------------------------

/// `payer` is read-only but signs: Anchor's `Signer` does not require writable.
fn s_payer_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, false, true, true);
    let r = c.send(i, &[]);
    c.finish(r, &[c.fee_payer.pubkey(), kp(3).pubkey(), change.pubkey()])
}

/// Trailing bytes after the discriminator: Anchor (and the port) ignore them.
fn s_trailing_bytes(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let mut i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    i.data.extend_from_slice(&[9, 9, 9, 9]);
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

/// A fifth, unused account: ignored.
fn s_extra_account(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let mut i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    i.accounts.push(AccountMeta::new(kp(6).pubkey(), false));
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

/// `account_to_change` duplicates the (program-owned, signing) payer: resolved to one account.
fn s_dup_payer_change(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = kp(4);
    c.fund(&payer, SOL, &PROGRAM_ID);
    let i = ix(&payer.pubkey(), &kp(3).pubkey(), &payer.pubkey(), &SYSTEM, true, true, true, true);
    let r = c.send(i, &[&payer]);
    c.finish(r, &[payer.pubkey(), kp(3).pubkey()])
}

/// `account_to_create` duplicates the payer: resolved to one account, still fine.
fn s_dup_payer_create(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let mut i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    i.accounts[1] = AccountMeta::new(c.fee_payer.pubkey(), true);
    let r = c.send(i, &[]);
    c.finish(r, &[c.fee_payer.pubkey(), change.pubkey()])
}

/// `account_to_create` duplicates `account_to_change` (a program-owned account).
fn s_dup_create_change(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let mut i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    i.accounts[1] = AccountMeta::new(change.pubkey(), false);
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

// ---- malformed data ----------------------------------------------------------------------------

fn malformed(so: &[u8], which: u8) -> Outcome {
    let mut c = ctx(so);
    let change = kp(2);
    c.fund(&change, SOL, &PROGRAM_ID);
    let mut i = ix(&c.fee_payer.pubkey(), &kp(3).pubkey(), &change.pubkey(), &SYSTEM, true, true, true, true);
    match which {
        0 => i.data = vec![],                    // no data
        1 => i.data.truncate(4),                  // discriminator cut short
        2 => i.data[0] ^= 0xff,                   // unknown discriminator
        _ => unreachable!(),
    }
    let r = c.send(i, &[]);
    c.finish(r, &[change.pubkey()])
}

fn main() {
    let anchor = read_so(
        "ANCHOR_CHECKING_ACCOUNTS_SO",
        "../../program-examples/basics/checking-accounts/anchor/target/deploy/checking_account_program.so",
    );
    let lean = read_so("LEAN_CHECKING_ACCOUNTS_SO", "../build/foundation_checking_accounts.so");
    println!("Anchor .so: {} bytes   Lean .so: {} bytes", anchor.len(), lean.len());

    let m0: Scenario = |s| malformed(s, 0);
    let m1: Scenario = |s| malformed(s, 1);
    let m2: Scenario = |s| malformed(s, 2);
    let scenarios: Vec<(&str, Scenario)> = vec![
        ("orig: check_accounts", s_orig),
        ("check: payer not signer", s_unsigned_payer),
        ("check: account_to_create read-only", s_create_readonly),
        ("check: account_to_change read-only", s_change_readonly),
        ("check: account_to_change foreign owner", s_change_foreign),
        ("check: account_to_change nonexistent", s_change_nonexistent),
        ("check: wrong system program (executable)", s_sys_wrong_program),
        ("check: system slot data account", s_sys_data_account),
        ("accounts: only three passed", s_three_accounts),
        ("order: unsigned payer + wrong sys -> 3010", s_order_unsigned_and_wrongsys),
        ("order: readonly create + wrong sys -> 3008", s_order_create_ro_and_wrongsys),
        ("order: readonly + foreign change -> 2000", s_order_change_ro_and_foreign),
        ("order: foreign change + wrong sys -> 3008", s_order_foreign_and_wrongsys),
        ("ok: payer read-only but signing", s_payer_readonly),
        ("ok: trailing bytes after discriminator", s_trailing_bytes),
        ("ok: extra fifth account", s_extra_account),
        ("ok: account_to_change == payer", s_dup_payer_change),
        ("ok: account_to_create == payer", s_dup_payer_create),
        ("ok: account_to_create == account_to_change", s_dup_create_change),
        ("bad data: empty", m0),
        ("bad data: truncated discriminator", m1),
        ("bad data: unknown discriminator", m2),
    ];

    let mut mismatches = 0;
    println!("{:<48} {:<8} {:<8} {}", "scenario", "anchor", "lean", "verdict");
    for (name, f) in &scenarios {
        let a = f(&anchor);
        let l = f(&lean);
        // Strict on semantics: success/failure, the exact runtime error, and all tracked accounts
        // must agree. Compute units are reported separately (the Lean build is far cheaper).
        let verdict = if a.ok == l.ok && a.err == l.err && a.accounts == l.accounts {
            "MATCH"
        } else {
            mismatches += 1;
            "MISMATCH"
        };
        println!(
            "{:<48} {:<8} {:<8} {}",
            name,
            if a.ok { "ok".to_string() } else { "fail".to_string() },
            if l.ok { "ok".to_string() } else { "fail".to_string() },
            verdict
        );
        if a != l {
            println!("    anchor: {:?}\n    lean:   {:?}", a, l);
        }
    }

    // Assertions mirroring the original test and the Anchor error codes (on BOTH builds).
    for (label, so) in [("anchor", &anchor), ("lean", &lean)] {
        let o = s_orig(so);
        assert!(o.ok, "{label}: check_accounts must succeed");
        assert!(o.accounts[1].is_none(), "{label}: account_to_create must not be created");
        assert_eq!(
            o.accounts[2].as_ref().map(|a| (a.0, a.1)),
            Some((SOL, PROGRAM_ID)),
            "{label}: account_to_change must keep its lamports and program ownership"
        );
        let expect = |o: &Outcome, code: u64| {
            assert!(!o.ok, "{label}: expected failure");
            assert!(
                o.err.contains(&format!("Custom({code})")),
                "{label}: expected Custom({code}), got {}",
                o.err
            );
        };
        expect(&s_unsigned_payer(so), 3010);
        expect(&s_create_readonly(so), 2000);
        expect(&s_change_readonly(so), 2000);
        expect(&s_change_foreign(so), 2004);
        expect(&s_change_nonexistent(so), 2004);
        expect(&s_sys_wrong_program(so), 3008);
        expect(&s_sys_data_account(so), 3008);
        expect(&s_three_accounts(so), 3005);
        expect(&malformed(so, 0), 101);
        expect(&malformed(so, 1), 101);
        expect(&malformed(so, 2), 101);
        // The violated-check scenarios must leave every tracked balance and owner untouched.
        for f in [
            s_unsigned_payer as Scenario,
            s_create_readonly,
            s_change_readonly,
            s_change_foreign,
            s_sys_wrong_program,
        ] {
            let o = f(so);
            assert!(!o.ok, "{label}: failure scenario must fail");
            assert!(
                o.accounts.iter().all(|a| a.as_ref().map(|a| a.0) != Some(0)),
                "{label}: no account may be drained"
            );
        }
    }

    println!("\ncompute units (original-test scenario):");
    let a = s_orig(&anchor);
    let l = s_orig(&lean);
    println!("{:<48} {:>8} {:>8}", "scenario", "anchor", "lean");
    println!("{:<48} {:>8} {:>8}", "orig: check_accounts", a.cu, l.cu);
    println!("\n.so size: anchor {} bytes, lean {} bytes", anchor.len(), lean.len());
    if mismatches > 0 {
        eprintln!("{mismatches} scenario(s) MISMATCHED");
        std::process::exit(1);
    }
    println!("ALL {} SCENARIOS MATCH (success/failure, error, lamports, owner and data)", scenarios.len());
}
