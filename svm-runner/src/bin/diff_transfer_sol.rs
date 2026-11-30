//! Differential LiteSVM test: the Lean port `build/foundation_transfer_sol.so` against the prebuilt
//! Anchor program `program-examples/basics/transfer-sol/anchor/target/deploy/transfer_sol.so`,
//! both deployed under the same program id.
//!
//! The first three scenarios are the three tests of the original `test_transfer_sol.rs`; the rest
//! probe the remaining failure paths. For every scenario each build runs on a fresh LiteSVM and the
//! outcome (success/failure, lamports, owner and data of every involved account) must be identical.
//!
//! Run: `cargo run --offline --release --bin diff_transfer_sol` (from `lean-svm/svm-runner`).
//! Override the Anchor binary with `ANCHOR_TRANSFER_SOL_SO=/path/to/transfer_sol.so`.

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

const PROGRAM_ID: Address = address!("4fQVnLWKKKYxtxgGn7Haw8v2g2Hzbu8K61JvWKvqAi7W");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const SOL: u64 = 1_000_000_000;

fn disc(name: &str) -> [u8; 8] {
    let h = Sha256::digest(format!("global:{name}").as_bytes());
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

    /// `system_instruction::create_account(fee_payer, new, lamports, 0, owner)` as in the original test.
    fn create_account(&mut self, new: &Keypair, lamports: u64, owner: &Address) {
        let mut data = vec![0u8; 4];
        data.extend_from_slice(&lamports.to_le_bytes());
        data.extend_from_slice(&0u64.to_le_bytes());
        data.extend_from_slice(owner.as_ref());
        let ix = Instruction {
            program_id: SYSTEM,
            accounts: vec![
                AccountMeta::new(self.fee_payer.pubkey(), true),
                AccountMeta::new(new.pubkey(), true),
            ],
            data,
        };
        let (ok, err, _) = self.send(ix, &[new]);
        assert!(ok, "create_account failed: {err}");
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

fn ix_data(name: &str, amount: u64) -> Vec<u8> {
    let mut d = disc(name).to_vec();
    d.extend_from_slice(&amount.to_le_bytes());
    d
}

fn cpi_ix(payer: &Address, recipient: &Address, sys: &Address, amount: u64) -> Instruction {
    Instruction {
        program_id: PROGRAM_ID,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(*recipient, false),
            AccountMeta::new_readonly(*sys, false),
        ],
        data: ix_data("transfer_sol_with_cpi", amount),
    }
}

fn prog_ix(payer: &Address, recipient: &Address, amount: u64) -> Instruction {
    Instruction {
        program_id: PROGRAM_ID,
        accounts: vec![AccountMeta::new(*payer, true), AccountMeta::new(*recipient, false)],
        data: ix_data("transfer_sol_with_program", amount),
    }
}

type Scenario = fn(&[u8]) -> Outcome;

// ---- the three scenarios of the original test file ------------------------------------------

fn s_cpi(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let recipient = kp(2);
    let payer = c.fee_payer.insecure_clone();
    let ix = cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, SOL);
    let r = c.send(ix, &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

fn s_program(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    let ix = prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL);
    let r = c.send(ix, &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

fn s_attacker(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let victim = kp(3);
    c.create_account(&victim, SOL, &PROGRAM_ID);
    let attacker = kp(2);
    let mut ix = prog_ix(&victim.pubkey(), &attacker.pubkey(), SOL);
    ix.accounts[0].is_signer = false;
    let r = c.send(ix, &[]);
    c.finish(r, &[victim.pubkey(), attacker.pubkey()])
}

// ---- extra scenarios ---------------------------------------------------------------------------

/// Program variant, payer is system-owned (not owned by the program) and signs.
fn s_prog_wrong_owner(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &SYSTEM);
    let recipient = kp(2);
    let r = c.send(prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL / 2), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant, program-owned payer holds 1 SOL, asks for 2 SOL.
fn s_prog_insufficient(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    let r = c.send(prog_ix(&payer_account.pubkey(), &recipient.pubkey(), 2 * SOL), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant: the whole balance (`amount == balance`) and an existing recipient.
fn s_prog_drain_existing_recipient(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    c.svm
        .set_account(recipient.pubkey(), Account { lamports: 7 * SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let r = c.send(prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant, `amount == 0`.
fn s_prog_zero(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    let r = c.send(prog_ix(&payer_account.pubkey(), &recipient.pubkey(), 0), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant: crediting the recipient would overflow `u64`.
fn s_prog_recipient_overflow(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    c.svm
        .set_account(recipient.pubkey(), Account { lamports: u64::MAX - 5, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let r = c.send(prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant: recipient is not a System account (owned by the program).
fn s_prog_recipient_not_system(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    let recipient = kp(2);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    c.create_account(&recipient, SOL, &PROGRAM_ID);
    let r = c.send(prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL / 2), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant: payer account is read-only in the transaction.
fn s_prog_payer_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    let mut ix = prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL / 2);
    ix.accounts[0].is_writable = false;
    let r = c.send(ix, &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant: recipient account is read-only.
fn s_prog_recipient_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    c.svm
        .set_account(recipient.pubkey(), Account { lamports: SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let mut ix = prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL / 2);
    ix.accounts[1].is_writable = false;
    let r = c.send(ix, &[&payer_account]);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

/// Program variant: the same account as payer and recipient.
fn s_prog_same_account(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let r = c.send(prog_ix(&payer_account.pubkey(), &payer_account.pubkey(), SOL / 2), &[&payer_account]);
    c.finish(r, &[payer_account.pubkey()])
}

/// CPI variant, payer asks for more than it owns.
fn s_cpi_insufficient(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let recipient = kp(2);
    let payer = c.fee_payer.insecure_clone();
    let r = c.send(cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, 10 * SOL), &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant, existing recipient, `amount == 0`.
fn s_cpi_zero(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let recipient = kp(2);
    c.svm
        .set_account(recipient.pubkey(), Account { lamports: SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let payer = c.fee_payer.insecure_clone();
    let r = c.send(cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, 0), &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant, separate payer account (not the fee payer).
fn s_cpi_separate_payer(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = kp(4);
    c.svm
        .set_account(payer.pubkey(), Account { lamports: 3 * SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let recipient = kp(2);
    let r = c.send(cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, SOL), &[&payer]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey(), c.fee_payer.pubkey()])
}

/// CPI variant: payer not a signer.
fn s_cpi_payer_not_signer(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = kp(4);
    c.svm
        .set_account(payer.pubkey(), Account { lamports: 3 * SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let recipient = kp(2);
    let mut ix = cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, SOL);
    ix.accounts[0].is_signer = false;
    let r = c.send(ix, &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant: recipient is owned by the program, not the System Program.
fn s_cpi_recipient_not_system(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let recipient = kp(2);
    c.create_account(&recipient, SOL, &PROGRAM_ID);
    let payer = c.fee_payer.insecure_clone();
    let r = c.send(cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, SOL), &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant: the third account is not the System Program (a fake program that is executable).
fn s_cpi_wrong_system_program(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let recipient = kp(2);
    let payer = c.fee_payer.insecure_clone();
    // The transfer program itself is an executable account that is not the System Program.
    let r = c.send(cpi_ix(&payer.pubkey(), &recipient.pubkey(), &PROGRAM_ID, SOL), &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant: payer account is read-only.
fn s_cpi_payer_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = kp(4);
    c.svm
        .set_account(payer.pubkey(), Account { lamports: 3 * SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let recipient = kp(2);
    let mut ix = cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, SOL);
    ix.accounts[0].is_writable = false;
    let r = c.send(ix, &[&payer]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant: recipient account is read-only.
fn s_cpi_recipient_readonly(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let recipient = kp(2);
    c.svm
        .set_account(recipient.pubkey(), Account { lamports: SOL, owner: SYSTEM, ..Default::default() })
        .unwrap();
    let payer = c.fee_payer.insecure_clone();
    let mut ix = cpi_ix(&payer.pubkey(), &recipient.pubkey(), &SYSTEM, SOL);
    ix.accounts[1].is_writable = false;
    let r = c.send(ix, &[]);
    c.finish(r, &[payer.pubkey(), recipient.pubkey()])
}

/// CPI variant: payer and recipient are the same account.
fn s_cpi_same_account(so: &[u8]) -> Outcome {
    let mut c = ctx(so);
    let payer = c.fee_payer.insecure_clone();
    let r = c.send(cpi_ix(&payer.pubkey(), &payer.pubkey(), &SYSTEM, SOL), &[]);
    c.finish(r, &[payer.pubkey()])
}

/// Malformed instruction data / accounts, on both instructions.
fn malformed(so: &[u8], which: u8) -> Outcome {
    let mut c = ctx(so);
    let payer_account = kp(3);
    c.create_account(&payer_account, SOL, &PROGRAM_ID);
    let recipient = kp(2);
    let mut ix = prog_ix(&payer_account.pubkey(), &recipient.pubkey(), SOL / 2);
    let signers: Vec<&Keypair> = vec![&payer_account];
    match which {
        0 => ix.data = vec![],                                  // no data
        1 => ix.data.truncate(12),                              // amount cut short
        2 => ix.data[0] ^= 0xff,                                // unknown discriminator
        3 => { ix.accounts.truncate(1); }                       // missing recipient
        4 => { ix.data.extend_from_slice(&[9, 9, 9, 9]); }      // trailing bytes (Anchor ignores them)
        5 => { ix.data = ix_data("transfer_sol_with_cpi", SOL / 2); ix.accounts.truncate(2); } // cpi, 2 accounts
        _ => unreachable!(),
    }
    let r = c.send(ix, &signers);
    c.finish(r, &[payer_account.pubkey(), recipient.pubkey()])
}

fn main() {
    let anchor = read_so(
        "ANCHOR_TRANSFER_SOL_SO",
        "../../program-examples/basics/transfer-sol/anchor/target/deploy/transfer_sol.so",
    );
    let lean = read_so("LEAN_TRANSFER_SOL_SO", "../build/foundation_transfer_sol.so");
    println!("Anchor .so: {} bytes   Lean .so: {} bytes", anchor.len(), lean.len());

    let m0: Scenario = |s| malformed(s, 0);
    let m1: Scenario = |s| malformed(s, 1);
    let m2: Scenario = |s| malformed(s, 2);
    let m3: Scenario = |s| malformed(s, 3);
    let m4: Scenario = |s| malformed(s, 4);
    let m5: Scenario = |s| malformed(s, 5);
    let scenarios: Vec<(&str, Scenario)> = vec![
        ("orig: transfer_sol_with_cpi", s_cpi),
        ("orig: transfer_sol_with_program", s_program),
        ("orig: attacker_cannot_drain_program_owned_account", s_attacker),
        ("prog: payer not owned by program", s_prog_wrong_owner),
        ("prog: insufficient funds", s_prog_insufficient),
        ("prog: drain whole balance to existing recipient", s_prog_drain_existing_recipient),
        ("prog: amount 0", s_prog_zero),
        ("prog: recipient balance overflow", s_prog_recipient_overflow),
        ("prog: recipient not system-owned", s_prog_recipient_not_system),
        ("prog: payer read-only", s_prog_payer_readonly),
        ("prog: recipient read-only", s_prog_recipient_readonly),
        ("prog: payer == recipient", s_prog_same_account),
        ("cpi: insufficient funds", s_cpi_insufficient),
        ("cpi: amount 0 to existing recipient", s_cpi_zero),
        ("cpi: separate payer account", s_cpi_separate_payer),
        ("cpi: payer not signer", s_cpi_payer_not_signer),
        ("cpi: recipient not system-owned", s_cpi_recipient_not_system),
        ("cpi: wrong system program", s_cpi_wrong_system_program),
        ("cpi: payer read-only", s_cpi_payer_readonly),
        ("cpi: recipient read-only", s_cpi_recipient_readonly),
        ("cpi: payer == recipient", s_cpi_same_account),
        ("bad data: empty", m0),
        ("bad data: truncated amount", m1),
        ("bad data: unknown discriminator", m2),
        ("bad accounts: recipient missing", m3),
        ("data: trailing bytes after amount", m4),
        ("cpi with only 2 accounts", m5),
    ];

    let mut mismatches = 0;
    let mut cu_rows = vec![];
    println!("{:<52} {:<8} {:<8} {}", "scenario", "anchor", "lean", "verdict");
    for (name, f) in &scenarios {
        let a = f(&anchor);
        let l = f(&lean);
        let same_state = a.accounts == l.accounts;
        let same_ok = a.ok == l.ok;
        // Anchor custom codes are mirrored where the original program returns them.
        let same_err = a.ok || a.err == l.err;
        let verdict = if same_ok && same_state {
            if same_err { "MATCH" } else { "MATCH (different error code)" }
        } else {
            mismatches += 1;
            "MISMATCH"
        };
        println!(
            "{:<52} {:<8} {:<8} {}",
            name,
            if a.ok { "ok".to_string() } else { "fail".to_string() },
            if l.ok { "ok".to_string() } else { "fail".to_string() },
            verdict
        );
        if !same_err && same_ok {
            println!("    anchor error: {}\n    lean   error: {}", a.err, l.err);
        }
        if !(same_ok && same_state) {
            println!("    anchor: {:?}\n    lean:   {:?}", a, l);
        }
        if name.starts_with("orig:") {
            cu_rows.push((*name, a.cu, l.cu));
        }
    }

    // Assertions mirroring the original test file (on BOTH builds).
    for (label, so) in [("anchor", &anchor), ("lean", &lean)] {
        let o = s_cpi(so);
        assert!(o.ok, "{label}: transfer_sol_with_cpi must succeed");
        assert_eq!(o.accounts[1].as_ref().map(|a| a.0), Some(SOL), "{label}: recipient must hold 1 SOL");
        let o = s_program(so);
        assert!(o.ok, "{label}: transfer_sol_with_program must succeed");
        assert_eq!(o.accounts[1].as_ref().map(|a| a.0), Some(SOL), "{label}: recipient must hold 1 SOL");
        let o = s_attacker(so);
        assert!(!o.ok, "{label}: attacker must fail");
        assert!(o.err.contains("Custom(3010)"), "{label}: AccountNotSigner (3010) expected, got {}", o.err);
        assert_eq!(o.accounts[0].as_ref().map(|a| a.0), Some(SOL), "{label}: victim keeps 1 SOL");
        assert!(o.accounts[1].is_none(), "{label}: attacker recipient must not exist");
    }

    println!("\ncompute units (original-test scenarios):");
    println!("{:<52} {:>8} {:>8}", "scenario", "anchor", "lean");
    for (n, a, l) in &cu_rows {
        println!("{:<52} {:>8} {:>8}", n, a, l);
    }
    println!("\n.so size: anchor {} bytes, lean {} bytes", anchor.len(), lean.len());
    if mismatches > 0 {
        eprintln!("{mismatches} scenario(s) MISMATCHED");
        std::process::exit(1);
    }
    println!("ALL {} SCENARIOS MATCH (success/failure, lamports, owner and data)", scenarios.len());
}
