/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.SLock`'s spec.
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

/-- `lt.SLock(blk)`: an slock on the block `blk`, with a part of what the locks on `blk` protect; or
`false`, if another transaction has the xlock for too long. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.SLock.spec : Prop :=
  ∀ (lt : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R] (blk : BlockId),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLockTable lt γ R ∗ isBlockLock γ R blk }}
      (App (Val (lt @!! go.GoType.PointerType LockTable.ty @!! go!"SLock")) (Val #blk))
    {{ (ok : Bool), RET #ok; if ok then ownLock γ blk .slock ∗ R blk slockFrac else True }}

end spec

end Perennial
