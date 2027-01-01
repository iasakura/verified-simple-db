/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.tryLock`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTableBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

/-- `lt.tryLock(blk, xlock)`, called with the mutex held: `lock` without waiting. `m` is the Go map of
the lock table. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.tryLock.spec : Prop :=
  ∀ (lt m : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R]
    (locks : GMap BlockId BlockLocks) (blk : BlockId) (k : LockKind),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ lt.[LockTable, go!"locks"] ↦□ m ∗
        ownLockTable m γ R locks ∗ beforeLock γ R blk k }}
      (App (App (Val (lt @!! go.GoType.PointerType LockTable.ty @!! go!"tryLock")) (Val #blk)) (Val #k.isXLock))
    {{ (ok : Bool) (locks' : GMap BlockId BlockLocks), RET #ok; ownLockTable m γ R locks' ∗
        if ok then afterLock γ R blk k else beforeLock γ R blk k }}

end spec

end Perennial
