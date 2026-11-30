# Solana Foundation examples in lean-svm

This folder ports programs from the Solana Foundation's [program-examples](https://github.com/solana-developers/program-examples) from Anchor to lean-svm. Each port is a drop-in replacement: it takes the same instruction data, the same accounts in the same order, and returns the same Anchor error codes. Every port comes with kernel-checked proofs and a side-by-side test against the original Anchor build on LiteSVM.

The ports were written by [Oh My Sol](https://barestate.xyz/oh-my-sol), an open source AI agent for Solana, and checked again by hand.

## Results

| Program | Anchor `.so` | Lean `.so` | Anchor CU | Lean CU | Scenarios matched |
|---|---:|---:|---:|---:|---:|
| `basics/transfer-sol`, transfer through the System program | 95,696 B | 2,632 B | 2,764 | 1,280 | 27 of 27 |
| `basics/transfer-sol`, transfer inside the program | | | 924 | 121 | |
| `basics/checking-accounts` | 54,488 B | 1,496 B | 1,444 | 118 | 22 of 22 |

A scenario matches when both builds succeed or fail the same way and leave the same lamports, owner and data in every account. The scenarios include every case in the original Anchor test file plus attack and edge cases (wrong owner, missing signer, insufficient funds, overflow, read-only accounts, aliased accounts, bad instruction data, wrong system program).

## What is proved

[`TransferSol.lean`](TransferSol.lean)
- `withProgram_moves_exact_amount`: when `transfer_sol_with_program` succeeds, the payer loses exactly `amount`, the recipient gains exactly `amount`, and their total is conserved.
- `withProgram_rejects_foreign_payer`: a payer the program does not own is rejected and the VM state is unchanged.
- `withProgram_rejects_insufficient_funds`: a payer with less than `amount` is rejected and no balance changes.
- `withCpi_rejects_unsigned_payer`: the CPI variant rejects a payer that did not sign.

[`CheckingAccounts.lean`](CheckingAccounts.lean)
- `checkAccounts_success_implies_checks`: when `check_accounts` succeeds, the payer signed, both accounts are writable, `account_to_change` is owned by the program, and the system program account is the real System Program.
- One `rejects_*` theorem per check: each violated check fails with its exact Anchor error code and leaves the VM state unchanged.

No `sorry` and no new axioms. The checking-accounts theorems use only `propext`, `Classical.choice` and `Quot.sound`. `withProgram_moves_exact_amount` also inherits the `bv_decide` axioms of the existing `SvmState.readU64_writeU64_*` lemmas in `LeanSVM/Runtime.lean`, the same ones `Examples.Vault.vault_transfer_conserves_lamports` uses.

## Reproduce

```sh
lake build
lake exe lean-svm build Examples.Foundation.TransferSol Examples.Foundation.TransferSol.entrypoint -o build/foundation_transfer_sol.so
lake exe lean-svm build Examples.Foundation.CheckingAccounts Examples.Foundation.CheckingAccounts.entrypoint -o build/foundation_checking_accounts.so
cd svm-runner
cargo run --release --bin diff_transfer_sol
cargo run --release --bin diff_checking_accounts
```

The side-by-side tests load the original Anchor programs built with `cargo build-sbf` (Solana 4.4, sBPF v3) from a checkout of program-examples next to this repo.

## What comes next

A scan of all 46 Anchor examples found 3 portable today, 34 that need small additions to lean-svm, and 9 blocked (Metaplex, keccak and secp256k1, or size). Three additions unlock most of them: a System `CreateAccount` wrapper with rent (34 programs), the program derived address syscalls (24), and signer seeds beyond the fixed layout (18). Those are next, followed by `counter`, `pda-rent-payer` and `escrow`.
