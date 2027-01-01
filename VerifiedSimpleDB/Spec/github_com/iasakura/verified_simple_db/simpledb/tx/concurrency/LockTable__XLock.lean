/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.XLock`'s spec.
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

/-- `lt.XLock(blk)`: the xlock on the block `blk` in place of the slock that the caller has; or
`false`, if other transactions have slocks for too long. With the `R blk slockFrac` that the caller
got with its slock, `R blk (restFrac 1)` is `R blk 1` (`restFrac_one`). -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.XLock.spec : Prop :=
  ∀ (lt : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R] (blk : BlockId),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLockTable lt γ R ∗ ownLock γ blk .slock }}
      (App (Val (lt @!! go.GoType.PointerType LockTable.ty @!! go!"XLock")) (Val #blk))
    {{ (ok : Bool), RET #ok;
        if ok then ownLock γ blk .xlock ∗ R blk (restFrac 1) else ownLock γ blk .slock }}

end spec

end Perennial
