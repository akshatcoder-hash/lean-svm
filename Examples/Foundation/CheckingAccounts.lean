/-
  Examples.Foundation.CheckingAccounts
  Drop-in Lean port of the Solana Foundation Anchor example `basics/checking-accounts`
  (program id `ECWPhR3rJbaPfyNFgphnjxSEexbTArc7vxD8fnW6tgKw`).

  Instruction (8-byte Anchor discriminator `sha256("global:check_accounts")[..8]`, no arguments):
    `check_accounts()`  b7 42 c3 d4 80 ae 3f 6b
      0. `[signer, writable]` payer            (`Signer<'info>`)
      1. `[writable]`         account_to_create (`UncheckedAccount<'info>`, `#[account(mut)]`)
      2. `[writable]`         account_to_change (`UncheckedAccount<'info>`,
                                               `#[account(mut, owner = id())]`)
      3. `[]`                 system_program    (`Program<'info, System>`)

  The handler body is empty; everything it does is Anchor's account validation. Anchor applies
  the *type* checks of the `CheckingAccounts` struct first, in field order (`payer: Signer`,
  `system_program: Program<System>`), then the constraints of each field in field order
  (`account_to_create: mut`; `account_to_change: mut`, then `owner = id()`). This ordering was
  verified against the prebuilt Anchor binary: an unsigned payer beats a wrong system program
  (3010 < 3008), but a read-only `account_to_create` does not (3008 wins).

  Error codes are the Anchor ones, so a failing transaction reports the same custom code as the
  original program: `AccountNotSigner = 3010`, `InvalidProgramId = 3008`, `ConstraintMut = 2000`,
  `ConstraintOwner = 2004`, `AccountNotEnoughKeys = 3005`, `InstructionFallbackNotFound = 101`.
-/
import LeanSVM
import Std.Tactic.BVDecide

open LeanSVM

namespace Examples.Foundation.CheckingAccounts

-- Anchor framework error codes (`anchor_lang::error::ErrorCode`) used by the original program.
namespace AnchorErr
  abbrev instructionFallbackNotFound : UInt64 := 101
  /-- `ConstraintMut`: `#[account(mut)]` on a read-only account. -/
  abbrev constraintMut : UInt64 := 2000
  /-- `ConstraintOwner`: `owner = id()` violated. -/
  abbrev constraintOwner : UInt64 := 2004
  abbrev accountNotEnoughKeys : UInt64 := 3005
  /-- `InvalidProgramId`: `Program<System>` given another key. -/
  abbrev invalidProgramId : UInt64 := 3008
  /-- `AccountNotSigner`: `Signer<'info>` on an unsigned account. -/
  abbrev accountNotSigner : UInt64 := 3010
end AnchorErr

/-- `sha256("global:check_accounts")[..8]` read as a little-endian `u64`. -/
abbrev DISC : UInt64 := 0x6b3fae80d4c342b7

/-- Anchor `Signer<'info>`. -/
@[inline] def requireSigner (acc : AccountView) : SolanaM Unit := do
  let signed ← AccountView.isSigner acc
  SolanaM.require signed AnchorErr.accountNotSigner

/-- Anchor `#[account(mut)]`. -/
@[inline] def requireMut (acc : AccountView) : SolanaM Unit := do
  let w ← AccountView.isWritable acc
  SolanaM.require w AnchorErr.constraintMut

/-- Anchor `Program<'info, System>`: the account key is the System Program (32 zero bytes).
    (The System Program at that key is always executable, so Anchor's key check subsumes its
    executable check here; both builds return `InvalidProgramId = 3008` for any other key.) -/
@[inline] def requireSystemProgram (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.keyPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require ((w0 ||| w1 ||| w2 ||| w3) == 0) AnchorErr.invalidProgramId

/-- Anchor `owner = id()` on an `UncheckedAccount`. -/
@[inline] def requireOwnerProg (acc : AccountView) (progId : Ptr) : SolanaM Unit := do
  let owned ← pubkeyEq (AccountView.ownerPtr acc) progId
  SolanaM.require owned AnchorErr.constraintOwner

/-- All account checks of `check_accounts`, in Anchor's order: first the field *types*
    (`payer: Signer`, `system_program: Program<System>`), then the constraints
    (`account_to_create: mut`; `account_to_change: mut`, `owner = id()`). -/
@[inline] def checkAccounts (payer create change sys : AccountView) (progId : Ptr) :
    SolanaM Unit := do
  requireSigner payer
  requireSystemProgram sys
  requireMut create
  requireMut change
  requireOwnerProg change progId

/-- Resolve an account slot that may alias any of up to two earlier accounts. -/
@[inline] def resolveDup2 (acc : AccountView) (prev0 prev1 : AccountView) (err : UInt64) :
    SolanaM AccountView := do
  let d ← rawLoadU8 acc
  if d == ABI.nonDupMarker then return acc
  if d == 0 then return prev0
  if d == 1 then return prev1
  SolanaM.fail err

/-- Resolve an account slot that may alias any of up to three earlier accounts. -/
@[inline] def resolveDup3 (acc : AccountView) (prev0 prev1 prev2 : AccountView) (err : UInt64) :
    SolanaM AccountView := do
  let d ← rawLoadU8 acc
  if d == ABI.nonDupMarker then return acc
  if d == 0 then return prev0
  if d == 1 then return prev1
  if d == 2 then return prev2
  SolanaM.fail err

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 8) AnchorErr.instructionFallbackNotFound
  let disc ← loadU64 ix.ptr 0
  SolanaM.require (disc == DISC) AnchorErr.instructionFallbackNotFound
  SolanaM.require (n >= 4) AnchorErr.accountNotEnoughKeys
  let raw1 ← AccountView.nextCursor a0
  -- Anchor lets repeated keys alias an earlier account; a duplicate slot resolves to its view.
  let a1 ← AccountView.resolveDup raw1 0 a0 AnchorErr.constraintMut
  let raw2 ← AccountView.nextCursor raw1
  let a2 ← resolveDup2 raw2 a0 a1 AnchorErr.constraintMut
  let raw3 ← AccountView.nextCursor raw2
  let a3 ← resolveDup3 raw3 a0 a1 a2 AnchorErr.invalidProgramId
  checkAccounts a0 a1 a2 a3 progId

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

/-- The handler validates accounts and writes nothing, so it never changes VM state. -/
theorem checkAccounts_frozen (payer create change sys progId : Ptr) :
    Frozen (checkAccounts payer create change sys progId) := by
  unfold checkAccounts requireSigner requireMut requireSystemProgram requireOwnerProg
    AccountView.isSigner AccountView.isWritable AccountView.keyPtr AccountView.ownerPtr pubkeyEq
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

/-! #### Per-check exact lemmas -/

theorem requireSigner_ok (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsSignerOffset) ≠ 0) :
    requireSigner a s = .ok () s := by
  unfold requireSigner AccountView.isSigner rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, h]
theorem requireSigner_err (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsSignerOffset) = 0) :
    requireSigner a s = .err AnchorErr.accountNotSigner s := by
  unfold requireSigner AccountView.isSigner rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.fail, h]
theorem requireMut_ok (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsWritableOffset) ≠ 0) :
    requireMut a s = .ok () s := by
  unfold requireMut AccountView.isWritable rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, h]
theorem requireMut_err (a : AccountView) (s : SvmState) (h : s.readU8 (a + ABI.accIsWritableOffset) = 0) :
    requireMut a s = .err AnchorErr.constraintMut s := by
  unfold requireMut AccountView.isWritable rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, SolanaM.fail, h]

/-- The key of `a` is the System Program (32 zero bytes). -/
def IsSystemKey (s : SvmState) (a : AccountView) : Prop :=
  s.readU64 (a + ABI.accKeyOffset) = 0 ∧ s.readU64 (a + ABI.accKeyOffset + 8) = 0 ∧
  s.readU64 (a + ABI.accKeyOffset + 16) = 0 ∧ s.readU64 (a + ABI.accKeyOffset + 24) = 0

/-- The owner of `a` is the program with id at `progId`. -/
def OwnedByProg (s : SvmState) (a : AccountView) (progId : Ptr) : Prop :=
  s.readU64 (a + ABI.accOwnerOffset) = s.readU64 progId ∧
  s.readU64 (a + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8) ∧
  s.readU64 (a + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16) ∧
  s.readU64 (a + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24)

theorem requireSystemProgram_ok (a : AccountView) (s : SvmState) (h : IsSystemKey s a) :
    requireSystemProgram a s = .ok () s := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold requireSystemProgram AccountView.keyPtr loadU64 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.pure, SolanaM.bind, SolanaM.require, h0, h1, h2, h3]
theorem requireSystemProgram_err (a : AccountView) (s : SvmState) (h : ¬ IsSystemKey s a) :
    requireSystemProgram a s = .err AnchorErr.invalidProgramId s := by
  unfold IsSystemKey at h
  unfold requireSystemProgram AccountView.keyPtr loadU64 rawLoadU64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure]
  have : ¬ ((s.readU64 (a + ABI.accKeyOffset) ||| s.readU64 (a + ABI.accKeyOffset + 8) |||
      s.readU64 (a + ABI.accKeyOffset + 16) ||| s.readU64 (a + ABI.accKeyOffset + 24)) = 0) := by
    intro hz; apply h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
  simp [this, SolanaM.fail]

theorem requireOwnerProg_ok (a : AccountView) (progId : Ptr) (s : SvmState) (h : OwnedByProg s a progId) :
    requireOwnerProg a progId s = .ok () s := by
  have ho := pubkeyEq_spec (AccountView.ownerPtr a) progId s
  simp only [AccountView.ownerPtr] at ho
  unfold OwnedByProg at h
  unfold requireOwnerProg
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, AccountView.ownerPtr, ho]
  split
  · rfl
  · next hf =>
      exact absurd h (fun hx => hf ((decide_eq_true_iff).mpr hx))
theorem requireOwnerProg_err (a : AccountView) (progId : Ptr) (s : SvmState)
    (h : ¬ OwnedByProg s a progId) :
    requireOwnerProg a progId s = .err AnchorErr.constraintOwner s := by
  have ho := pubkeyEq_spec (AccountView.ownerPtr a) progId s
  simp only [AccountView.ownerPtr] at ho
  unfold OwnedByProg at h
  unfold requireOwnerProg
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, AccountView.ownerPtr, ho]
  split
  · next hf => exact absurd ((decide_eq_true_iff).mp hf) h
  · rfl

/-! #### Success theorem: success implies every Anchor check held -/

/-- **Success theorem**: if `check_accounts` succeeds, the VM state is untouched and every Anchor
    check held: `payer` signed the transaction, `account_to_create` and `account_to_change` were
    writable, `account_to_change` was owned by this program, and `system_program` was the real
    System Program. -/
theorem checkAccounts_success_implies_checks (payer create change sys progId : Ptr)
    (s s' : SvmState) (h : checkAccounts payer create change sys progId s = .ok () s') :
    s' = s ∧
    s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (create + ABI.accIsWritableOffset) ≠ 0 ∧
    s.readU8 (change + ABI.accIsWritableOffset) ≠ 0 ∧
    OwnedByProg s change progId ∧
    IsSystemKey s sys := by
  by_cases hs : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0
  · by_cases hsys : IsSystemKey s sys
    · by_cases hm1 : s.readU8 (create + ABI.accIsWritableOffset) ≠ 0
      · by_cases hm2 : s.readU8 (change + ABI.accIsWritableOffset) ≠ 0
        · by_cases hown : OwnedByProg s change progId
          · have hok : checkAccounts payer create change sys progId s = .ok () s := by
              unfold checkAccounts
              simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
                requireMut_ok create s hm1, requireMut_ok change s hm2,
                requireOwnerProg_ok change progId s hown]
            rw [hok] at h
            simp only [SvmStep.ok.injEq] at h
            exact ⟨h.2.symm, hs, hm1, hm2, hown, hsys⟩
          · have herr : checkAccounts payer create change sys progId s =
                .err AnchorErr.constraintOwner s := by
              unfold checkAccounts
              simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
                requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
                requireMut_ok create s hm1, requireMut_ok change s hm2,
                requireOwnerProg_err change progId s hown]
            rw [herr] at h; exact absurd h (by simp)
        · have herr : checkAccounts payer create change sys progId s =
              .err AnchorErr.constraintMut s := by
            unfold checkAccounts
            simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
              requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
              requireMut_ok create s hm1, requireMut_err change s (by simpa using hm2)]
          rw [herr] at h; exact absurd h (by simp)
      · have herr : checkAccounts payer create change sys progId s =
            .err AnchorErr.constraintMut s := by
          unfold checkAccounts
          simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
            requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
            requireMut_err create s (by simpa using hm1)]
        rw [herr] at h; exact absurd h (by simp)
    · have herr : checkAccounts payer create change sys progId s =
          .err AnchorErr.invalidProgramId s := by
        unfold checkAccounts
        simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
          requireSigner_ok payer s hs, requireSystemProgram_err sys s hsys]
      rw [herr] at h; exact absurd h (by simp)
  · have herr : checkAccounts payer create change sys progId s =
        .err AnchorErr.accountNotSigner s := by
      unfold checkAccounts
      simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
        requireSigner_err payer s (by simpa using hs)]
    rw [herr] at h; exact absurd h (by simp)

/-! #### Failure theorems: each violated check fails, with no state change -/

/-- An unsigned `payer` fails with `AccountNotSigner (3010)` and the VM state untouched. -/
theorem rejects_unsigned_payer (payer create change sys progId : Ptr) (s : SvmState)
    (h : s.readU8 (payer + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (checkAccounts payer create change sys progId) s =
      (AnchorErr.accountNotSigner, s) := by
  unfold checkAccounts
  simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, requireSigner_err payer s h]

/-- A read-only `account_to_create` fails with `ConstraintMut (2000)`, state untouched. -/
theorem rejects_readonly_create (payer create change sys progId : Ptr) (s : SvmState)
    (hs : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0)
    (hsys : IsSystemKey s sys)
    (h : s.readU8 (create + ABI.accIsWritableOffset) = 0) :
    SolanaM.runEntry (checkAccounts payer create change sys progId) s =
      (AnchorErr.constraintMut, s) := by
  unfold checkAccounts
  simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
    requireMut_err create s h]

/-- A read-only `account_to_change` fails with `ConstraintMut (2000)`, state untouched. -/
theorem rejects_readonly_change (payer create change sys progId : Ptr) (s : SvmState)
    (hs : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0)
    (hsys : IsSystemKey s sys)
    (hm1 : s.readU8 (create + ABI.accIsWritableOffset) ≠ 0)
    (h : s.readU8 (change + ABI.accIsWritableOffset) = 0) :
    SolanaM.runEntry (checkAccounts payer create change sys progId) s =
      (AnchorErr.constraintMut, s) := by
  unfold checkAccounts
  simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
    requireMut_ok create s hm1, requireMut_err change s h]

/-- An `account_to_change` owned by anyone but this program fails with
    `ConstraintOwner (2004)`, state untouched. -/
theorem rejects_foreign_change (payer create change sys progId : Ptr) (s : SvmState)
    (hs : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0)
    (hsys : IsSystemKey s sys)
    (hm1 : s.readU8 (create + ABI.accIsWritableOffset) ≠ 0)
    (hm2 : s.readU8 (change + ABI.accIsWritableOffset) ≠ 0)
    (h : ¬ OwnedByProg s change progId) :
    SolanaM.runEntry (checkAccounts payer create change sys progId) s =
      (AnchorErr.constraintOwner, s) := by
  unfold checkAccounts
  simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    requireSigner_ok payer s hs, requireSystemProgram_ok sys s hsys,
    requireMut_ok create s hm1, requireMut_ok change s hm2,
    requireOwnerProg_err change progId s h]

/-- Any key but the System Program in the `system_program` slot fails with
    `InvalidProgramId (3008)`, state untouched. -/
theorem rejects_wrong_system (payer create change sys progId : Ptr) (s : SvmState)
    (hs : s.readU8 (payer + ABI.accIsSignerOffset) ≠ 0)
    (h : ¬ IsSystemKey s sys) :
    SolanaM.runEntry (checkAccounts payer create change sys progId) s =
      (AnchorErr.invalidProgramId, s) := by
  unfold checkAccounts
  simp [SolanaM.runEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    requireSigner_ok payer s hs, requireSystemProgram_err sys s h]

end Examples.Foundation.CheckingAccounts
