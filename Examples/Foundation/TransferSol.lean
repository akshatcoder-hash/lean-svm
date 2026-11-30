/-
  Examples.Foundation.TransferSol
  Drop-in Lean port of the Solana Foundation Anchor example `basics/transfer-sol`
  (program id `4fQVnLWKKKYxtxgGn7Haw8v2g2Hzbu8K61JvWKvqAi7W`).

  Instructions (8-byte Anchor discriminator `sha256("global:<name>")[..8]`, then a Borsh `u64`):
    `transfer_sol_with_cpi(amount)`      d1 6c 87 43 57 d9 d1 8f
      0. `[signer, writable]` payer
      1. `[writable]`         recipient (owned by the System Program)
      2. `[]`                 system program
    `transfer_sol_with_program(amount)`  5a bf 5b 43 4e ab f1 d0
      0. `[signer, writable]` payer (owned by THIS program)
      1. `[writable]`         recipient (owned by the System Program)

  Error codes are the Anchor ones (`AccountNotSigner = 3010`, ...), so a failing transaction
  reports the same custom code as the original program.
-/
import LeanSVM
import Examples.Vault
import Std.Tactic.BVDecide

open LeanSVM

namespace Examples.Foundation.TransferSol

-- Anchor framework error codes (`anchor_lang::error::ErrorCode`) used by the original program.
namespace AnchorErr
  abbrev instructionFallbackNotFound : UInt64 := 101
  abbrev instructionDidNotDeserialize : UInt64 := 102
  /-- `ConstraintMut`: `#[account(mut)]` on a read-only account. -/
  abbrev constraintMut : UInt64 := 2000
  /-- `ConstraintOwner`: `owner = id()` violated. -/
  abbrev constraintOwner : UInt64 := 2004
  abbrev accountNotEnoughKeys : UInt64 := 3005
  /-- `InvalidProgramId`: `Program<System>` given another key. -/
  abbrev invalidProgramId : UInt64 := 3008
  abbrev accountNotSigner : UInt64 := 3010
  abbrev accountNotSystemOwned : UInt64 := 3011
end AnchorErr

/-- `sha256("global:transfer_sol_with_cpi")[..8]` read as a little-endian `u64`. -/
abbrev DISC_CPI : UInt64 := 0x8fd1d95743876cd1
/-- `sha256("global:transfer_sol_with_program")[..8]` read as a little-endian `u64`. -/
abbrev DISC_PROGRAM : UInt64 := 0xd0f1ab4e435bbf5a

/-- Anchor `SystemAccount`: the account owner is the System Program (32 zero bytes). -/
@[inline] def requireSystemOwned (acc : AccountView) : SolanaM Unit := do
  let o := AccountView.ownerPtr acc
  let w0 ← loadU64 o 0
  let w1 ← loadU64 o 8
  let w2 ← loadU64 o 16
  let w3 ← loadU64 o 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) AnchorErr.accountNotSystemOwned

/-- Anchor `Program<System>`: the key is the System Program (32 zero bytes). -/
@[inline] def requireSystemProgram (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) AnchorErr.invalidProgramId

/-- Anchor `Signer`. -/
@[inline] def requireSigner (acc : AccountView) : SolanaM Unit := do
  let signed ← AccountView.isSigner acc
  SolanaM.require signed AnchorErr.accountNotSigner

/-- Anchor `#[account(mut)]`. -/
@[inline] def requireMut (acc : AccountView) : SolanaM Unit := do
  let w ← AccountView.isWritable acc
  SolanaM.require w AnchorErr.constraintMut

/-- All account checks of `TransferSolWithProgram`, in Anchor's order: first the field types
    (`payer: Signer`, `recipient: SystemAccount`), then the constraints
    (`payer: mut, owner = id()`; `recipient: mut`). -/
@[inline] def checkWithProgram (payer recipient : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireSigner payer
  requireSystemOwned recipient
  requireMut payer
  let owned ← pubkeyEq (AccountView.ownerPtr payer) progId
  SolanaM.require owned AnchorErr.constraintOwner
  requireMut recipient

/-- All account checks of `TransferSolWithCpi`, in Anchor's order. -/
@[inline] def checkWithCpi (payer recipient sysProg : AccountView) : SolanaM Unit := do
  requireSigner payer
  requireSystemOwned recipient
  requireSystemProgram sysProg
  requireMut payer
  requireMut recipient

/-- Handler of `transfer_sol_with_program`: debit `payer` and credit `recipient` directly
    (only legal because the program owns `payer`). Underflow/overflow abort the instruction. -/
@[inline] def transferSolWithProgram (payer recipient : AccountView) (progId : Ptr)
    (amount : UInt64) : SolanaM Unit := do
  checkWithProgram payer recipient progId
  Examples.Vault.transferLamports payer recipient amount

/-- Handler of `transfer_sol_with_cpi`: validates the accounts and CPIs `System::Transfer`. -/
@[inline] def transferSolWithCpi (payer recipient sysProg : AccountView) (amount : UInt64) :
    SolanaM Unit := do
  checkWithCpi payer recipient sysProg
  CPI.systemTransfer sysProg payer recipient amount

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 8) AnchorErr.instructionFallbackNotFound
  let disc ← loadU64 ix.ptr 0
  if disc == DISC_CPI then
    SolanaM.require (ix.len >= 16) AnchorErr.instructionDidNotDeserialize
    SolanaM.require (n >= 3) AnchorErr.accountNotEnoughKeys
    let amount ← loadU64 ix.ptr 8
    let raw1 ← AccountView.nextCursor a0
    let a2 ← AccountView.nextCursor raw1
    -- Anchor lets `payer` and `recipient` alias each other here; a duplicate slot resolves to a0.
    let a1 ← AccountView.resolveDup raw1 0 a0 AnchorErr.accountNotSystemOwned
    AccountView.requireNonDup a2 AnchorErr.invalidProgramId
    transferSolWithCpi a0 a1 a2 amount
  else if disc == DISC_PROGRAM then
    SolanaM.require (ix.len >= 16) AnchorErr.instructionDidNotDeserialize
    SolanaM.require (n >= 2) AnchorErr.accountNotEnoughKeys
    let amount ← loadU64 ix.ptr 8
    let raw1 ← AccountView.nextCursor a0
    let a1 ← AccountView.resolveDup raw1 0 a0 AnchorErr.accountNotSystemOwned
    transferSolWithProgram a0 a1 progId amount
  else
    SolanaM.fail AnchorErr.instructionFallbackNotFound

/-! ### Formal verification (no `sorry`, no custom axioms) -/

set_option linter.unusedSimpArgs false

/-- A step that never changes VM state: it either fails with a nonzero code and `s` untouched,
    or succeeds with `s`. -/
def Frozen {α : Type} (m : SolanaM α) : Prop :=
  ∀ s, (∃ c, c ≠ 0 ∧ m s = .err c s) ∨ ∃ a, m s = .ok a s

theorem Frozen.pure {α : Type} (a : α) : Frozen (SolanaM.pure a) := fun _ => Or.inr ⟨a, rfl⟩
theorem Frozen.fail {α : Type} (c : UInt64) (hc : c ≠ 0) : Frozen (SolanaM.fail (α := α) c) :=
  fun _ => Or.inl ⟨c, hc, rfl⟩
theorem Frozen.load8 (p : Ptr) : Frozen (rawLoadU8 p) := fun _ => Or.inr ⟨_, rfl⟩
theorem Frozen.load64 (p : Ptr) : Frozen (rawLoadU64 p) := fun _ => Or.inr ⟨_, rfl⟩
theorem Frozen.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : Frozen m) (hf : ∀ a, Frozen (f a)) : Frozen (SolanaM.bind m f) := by
  intro s
  rcases hm s with ⟨c, hc, h⟩ | ⟨a, h⟩
  · exact Or.inl ⟨c, hc, by simp [SolanaM.bind, h]⟩
  · have : SolanaM.bind m f s = f a s := by simp [SolanaM.bind, h]
    rw [this]; exact hf a s
theorem Frozen.ite {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : Frozen t) (he : Frozen e) : Frozen (if c then t else e) := by
  by_cases hc : c <;> simp [hc] <;> assumption
theorem Frozen.require (b : Bool) (c : UInt64) (hc : c ≠ 0) : Frozen (SolanaM.require b c) := by
  unfold SolanaM.require
  exact Frozen.ite (Frozen.pure _) (Frozen.fail _ hc)

theorem checkWithProgram_frozen (payer recipient progId : Ptr) :
    Frozen (checkWithProgram payer recipient progId) := by
  unfold checkWithProgram requireSigner requireSystemOwned requireMut AccountView.isSigner AccountView.isWritable AccountView.ownerPtr pubkeyEq loadU64
  simp only [Bind.bind, Pure.pure]
  repeat first
    | apply Frozen.bind
    | apply Frozen.load8
    | apply Frozen.load64
    | apply Frozen.require
    | apply Frozen.pure
    | apply Frozen.ite
    | decide
    | intro _
  done

theorem pubkeyEq_spec (p1 p2 : Ptr) (s : SvmState) :
    pubkeyEq p1 p2 s = .ok (decide (s.readU64 p1 = s.readU64 p2 ∧ s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧ s.readU64 (p1 + 24) = s.readU64 (p2 + 24))) s := by
  unfold pubkeyEq rawLoadU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure]
  by_cases h0 : s.readU64 p1 = s.readU64 p2 <;> by_cases h1 : s.readU64 (p1 + 8) = s.readU64 (p2 + 8) <;>
  by_cases h2 : s.readU64 (p1 + 16) = s.readU64 (p2 + 16) <;> by_cases h3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) <;>
  simp [h0, h1, h2, h3, SolanaM.bind, SolanaM.pure]

theorem transferLamports_ok (f t a : UInt64) (s s' : SvmState)
    (h : Examples.Vault.transferLamports f t a s = .ok () s') :
    a ≤ s.readU64 (f + ABI.accLamportsOffset) ∧
    s.readU64 (t + ABI.accLamportsOffset) ≤ s.readU64 (t + ABI.accLamportsOffset) + a ∧
    s' = (s.writeU64 (f + ABI.accLamportsOffset) (s.readU64 (f + ABI.accLamportsOffset) - a)).writeU64
           (t + ABI.accLamportsOffset) (s.readU64 (t + ABI.accLamportsOffset) + a) := by
  unfold Examples.Vault.transferLamports AccountView.lamports AccountView.setLamports checkedSub64 checkedAdd64 SolanaM.require rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.fail] at h
  by_cases h1 : s.readU64 (f + ABI.accLamportsOffset) ≥ a
  · by_cases h2 : s.readU64 (t + ABI.accLamportsOffset) + a ≥ s.readU64 (t + ABI.accLamportsOffset)
    · simp [h1, h2, SolanaM.pure, SolanaM.fail] at h
      exact ⟨h1, h2, h.symm⟩
    · simp [h1, h2, SolanaM.pure, SolanaM.fail] at h
  · simp [h1, SolanaM.pure, SolanaM.fail] at h

/-- **Success theorem**: if `transfer_sol_with_program` succeeds, exactly `amount` lamports moved from
    `payer` to `recipient`, with no wrap-around, so the payer+recipient total is conserved. -/
theorem withProgram_moves_exact_amount
    (payer recipient progId amount : UInt64) (s s' : SvmState)
    (hdisj : (payer + ABI.accLamportsOffset) + 8 ≤ (recipient + ABI.accLamportsOffset) ∨
             (recipient + ABI.accLamportsOffset) + 8 ≤ (payer + ABI.accLamportsOffset))
    (hp : payer + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hr : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (h : transferSolWithProgram payer recipient progId amount s = .ok () s') :
    amount.toNat ≤ (s.readU64 (payer + ABI.accLamportsOffset)).toNat ∧
    (s'.readU64 (payer + ABI.accLamportsOffset)).toNat =
      (s.readU64 (payer + ABI.accLamportsOffset)).toNat - amount.toNat ∧
    (s'.readU64 (recipient + ABI.accLamportsOffset)).toNat =
      (s.readU64 (recipient + ABI.accLamportsOffset)).toNat + amount.toNat ∧
    (s'.readU64 (payer + ABI.accLamportsOffset)).toNat + (s'.readU64 (recipient + ABI.accLamportsOffset)).toNat =
      (s.readU64 (payer + ABI.accLamportsOffset)).toNat + (s.readU64 (recipient + ABI.accLamportsOffset)).toNat := by
  unfold transferSolWithProgram at h
  rcases checkWithProgram_frozen payer recipient progId s with ⟨c, hc⟩ | ⟨a, hc⟩
  · simp [Bind.bind, SolanaM.bind, hc] at h
  · have h2 : Examples.Vault.transferLamports payer recipient amount s = .ok () s' := by
      simpa [Bind.bind, SolanaM.bind, hc] using h
    obtain ⟨h1, h3, h4⟩ := transferLamports_ok _ _ _ _ _ h2
    have hdisj' := hdisj.symm
    have e1 : s'.readU64 (recipient + ABI.accLamportsOffset) =
        s.readU64 (recipient + ABI.accLamportsOffset) + amount := by
      rw [h4, SvmState.readU64_writeU64_same]
    have e2 : s'.readU64 (payer + ABI.accLamportsOffset) =
        s.readU64 (payer + ABI.accLamportsOffset) - amount := by
      rw [h4, SvmState.readU64_writeU64_disjoint _ _ _ _ hdisj' hr hp, SvmState.readU64_writeU64_same]
    have hle := UInt64.le_iff_toNat_le.mp h1
    have hle2 := UInt64.le_iff_toNat_le.mp h3
    have hsub := UInt64.toNat_sub_of_le _ _ h1
    have hadd := UInt64.toNat_add (s.readU64 (recipient + ABI.accLamportsOffset)) amount
    have hb1 := UInt64.toNat_lt_size (s.readU64 (recipient + ABI.accLamportsOffset))
    have hb2 := UInt64.toNat_lt_size amount
    have hsz : UInt64.size = 18446744073709551616 := rfl
    have hsum : (s.readU64 (recipient + ABI.accLamportsOffset) + amount).toNat =
        (s.readU64 (recipient + ABI.accLamportsOffset)).toNat + amount.toNat := by
      rw [hsz] at hb1 hb2
      omega
    rw [e1, e2, hsub, hsum]
    refine ⟨hle, rfl, rfl, ?_⟩
    omega

theorem requireSigner_ok (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsSignerOffset) ≠ 0) :
    requireSigner a s = .ok () s := by
  unfold requireSigner AccountView.isSigner rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, h]
theorem requireSigner_err (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsSignerOffset) = 0) :
    requireSigner a s = .err AnchorErr.accountNotSigner s := by
  unfold requireSigner AccountView.isSigner rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.fail, h]
theorem requireMut_ok (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsWritableOffset) ≠ 0) :
    requireMut a s = .ok () s := by
  unfold requireMut AccountView.isWritable rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, h]
theorem requireMut_err (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsWritableOffset) = 0) :
    requireMut a s = .err AnchorErr.constraintMut s := by
  unfold requireMut AccountView.isWritable rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.fail, h]

/-- The owner of `a` is the System Program (32 zero bytes). -/
def SystemOwned (s : SvmState) (a : AccountView) : Prop :=
  s.readU64 (a + ABI.accOwnerOffset) = 0 ∧ s.readU64 (a + ABI.accOwnerOffset + 8) = 0 ∧
  s.readU64 (a + ABI.accOwnerOffset + 16) = 0 ∧ s.readU64 (a + ABI.accOwnerOffset + 24) = 0

theorem requireSystemOwned_ok (a : AccountView) (s : SvmState) (h : SystemOwned s a) :
    requireSystemOwned a s = .ok () s := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold requireSystemOwned AccountView.ownerPtr loadU64 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, h0, h1, h2, h3]
theorem requireSystemOwned_err (a : AccountView) (s : SvmState) (h : ¬ SystemOwned s a) :
    requireSystemOwned a s = .err AnchorErr.accountNotSystemOwned s := by
  unfold SystemOwned at h
  unfold requireSystemOwned AccountView.ownerPtr loadU64 rawLoadU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure]
  have : ¬ ((s.readU64 (a + ABI.accOwnerOffset) ||| s.readU64 (a + ABI.accOwnerOffset + 8) |||
      s.readU64 (a + ABI.accOwnerOffset + 16) ||| s.readU64 (a + ABI.accOwnerOffset + 24)) = 0) := by
    intro hz; apply h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
  simp [this, SolanaM.fail]

theorem checkWithProgram_foreign_owner_exact (payer recipient progId : UInt64) (s : SvmState)
    (hsig : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0)
    (hsys : SystemOwned s recipient)
    (hw : s.readU8 (payer + ABI.accIsWritableOffset) ≠ 0)
    (hne : ¬ (s.readU64 (payer + ABI.accOwnerOffset) = s.readU64 progId ∧
              s.readU64 (payer + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8) ∧
              s.readU64 (payer + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16) ∧
              s.readU64 (payer + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))) :
    checkWithProgram payer recipient progId s = .err AnchorErr.constraintOwner s := by
  unfold checkWithProgram
  have hp := pubkeyEq_spec (AccountView.ownerPtr payer) progId s
  simp only [AccountView.ownerPtr] at hp
  simp [Bind.bind, Pure.pure, SolanaM.bind, requireSigner_ok _ _ hsig, requireSystemOwned_ok _ _ hsys,
    requireMut_ok _ _ hw, hp, hne, SolanaM.require, SolanaM.fail, AccountView.ownerPtr]

/-- **Wrong-owner theorem**: if the payer is not owned by the program (some word of its 32-byte
    owner differs from the program id), `transfer_sol_with_program` fails with a nonzero code and
    leaves the whole VM state (every balance) unchanged. -/
theorem withProgram_rejects_foreign_payer (payer recipient progId amount : UInt64) (s : SvmState)
    (hne : ¬ (s.readU64 (payer + ABI.accOwnerOffset) = s.readU64 progId ∧
              s.readU64 (payer + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8) ∧
              s.readU64 (payer + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16) ∧
              s.readU64 (payer + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24))) :
    ∃ c, c ≠ 0 ∧ SolanaM.runEntry (transferSolWithProgram payer recipient progId amount) s = (c, s) := by
  have hp := pubkeyEq_spec (AccountView.ownerPtr payer) progId s
  simp only [AccountView.ownerPtr] at hp
  unfold transferSolWithProgram checkWithProgram
  by_cases hsig : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0
  · by_cases hsys : SystemOwned s recipient
    · by_cases hw : s.readU8 (payer + ABI.accIsWritableOffset) ≠ 0
      · refine ⟨AnchorErr.constraintOwner, by decide, ?_⟩
        simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, requireSigner_ok _ _ hsig,
          requireSystemOwned_ok _ _ hsys, requireMut_ok _ _ hw, hp, hne, SolanaM.require, SolanaM.fail, AccountView.ownerPtr]
      · refine ⟨AnchorErr.constraintMut, by decide, ?_⟩
        simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, requireSigner_ok _ _ hsig,
          requireSystemOwned_ok _ _ hsys, requireMut_err _ _ (by simpa using hw)]
    · refine ⟨AnchorErr.accountNotSystemOwned, by decide, ?_⟩
      simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, requireSigner_ok _ _ hsig,
        requireSystemOwned_err _ _ hsys]
  · refine ⟨AnchorErr.accountNotSigner, by decide, ?_⟩
    simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, requireSigner_err _ _ (by simpa using hsig)]

/-- **Insufficient-funds theorem**: if the payer holds fewer lamports than `amount`,
    `transfer_sol_with_program` fails with a nonzero code and changes no state at all. -/
theorem withProgram_rejects_insufficient_funds (payer recipient progId amount : UInt64) (s : SvmState)
    (hlt : s.readU64 (payer + ABI.accLamportsOffset) < amount) :
    ∃ c, c ≠ 0 ∧ SolanaM.runEntry (transferSolWithProgram payer recipient progId amount) s = (c, s) := by
  have hv := Examples.Vault.vault_rejects_insufficient_funds payer recipient amount s hlt
  have hv' : Examples.Vault.transferLamports payer recipient amount s = .err Err.insufficientFunds s := by
    unfold SolanaM.runEntry at hv
    split at hv
    · simp only [Prod.mk.injEq] at hv
      exact absurd hv.1 (by decide)
    · simp only [Prod.mk.injEq] at hv
      obtain ⟨h1, h2⟩ := hv
      subst h1; subst h2; rename_i heq; exact heq
  unfold transferSolWithProgram
  rcases checkWithProgram_frozen payer recipient progId s with ⟨c, hc, h⟩ | ⟨a, h⟩
  · refine ⟨c, hc, ?_⟩
    simp [SolanaM.runEntry, Bind.bind, SolanaM.bind, h]
  · refine ⟨Err.insufficientFunds, by decide, ?_⟩
    simp [SolanaM.runEntry, Bind.bind, SolanaM.bind, h, hv']

/-- Bonus: the CPI variant never reaches the System Program for an unsigned payer. -/
theorem withCpi_rejects_unsigned_payer (payer recipient sysProg amount : UInt64) (s : SvmState)
    (hns : s.readU8 (payer + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (transferSolWithCpi payer recipient sysProg amount) s =
      (AnchorErr.accountNotSigner, s) := by
  unfold transferSolWithCpi checkWithCpi
  simp [SolanaM.runEntry, Bind.bind, SolanaM.bind, requireSigner_err _ _ hns]

end Examples.Foundation.TransferSol
