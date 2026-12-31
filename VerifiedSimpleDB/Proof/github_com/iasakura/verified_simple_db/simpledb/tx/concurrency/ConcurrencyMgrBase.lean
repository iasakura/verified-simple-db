/-
The ownership of a `ConcurrencyMgr`.

`ownConcurrencyMgr cm γ R locks`: the transaction of `cm` has the locks `locks`
(`GMap BlockId LockKind`) of the lock table `γ`. What the locks protect is not in it: the
functions `SLock` and `XLock` give `R blk q` to the transaction, and `Release` takes it back. So a
transaction can keep what it knows of a block from its first access to the block until its end.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTableBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

namespace github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

open github_com.iasakura.verified_simple_db.simpledb.file

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

/-- `cm` is the concurrency manager of a transaction that has the locks `locks`. -/
def ownConcurrencyMgr (cm : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF)
    (locks : GMap BlockId LockKind) : IProp GF :=
  iprop(∃ (lt m : Loc),
    "locktbl" ∷ cm.[ConcurrencyMgr, go!"locktbl"] ↦ lt ∗
    "locks" ∷ cm.[ConcurrencyMgr, go!"locks"] ↦ m ∗
    "Hm" ∷ m ↦$ GMap.fmap LockKind.isXLock locks ∗
    "#Hlt" ∷ isLockTable lt γ R ∗
    "Hlocks" ∷ ([∗map] blk ↦ k ∈ locks, ownLock γ blk k))

theorem ownConcurrencyMgr_open (cm : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF)
    (locks : GMap BlockId LockKind) :
    ownConcurrencyMgr cm γ R locks ⊣⊢ ∃ (lt m : Loc),
      cm.[ConcurrencyMgr, go!"locktbl"] ↦ lt ∗ cm.[ConcurrencyMgr, go!"locks"] ↦ m ∗
      m ↦$ GMap.fmap LockKind.isXLock locks ∗ isLockTable lt γ R ∗
      [∗map] blk ↦ k ∈ locks, ownLock γ blk k := .rfl

end defs

end github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

end Perennial
