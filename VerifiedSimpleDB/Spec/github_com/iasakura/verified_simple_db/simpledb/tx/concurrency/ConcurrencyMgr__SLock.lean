/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.ConcurrencyMgr.SLock`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgrBase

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

/-- `cm.SLock(blk)`: the transaction has a lock on the block `blk`, if the result is `true`. If it had
none before, it gets an slock, with a part of what the locks on `blk` protect. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.spec : Prop :=
  ∀ (cm : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R]
    (locks : GMap BlockId LockKind) (blk : BlockId),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownConcurrencyMgr cm γ R locks ∗ isBlockLock γ R blk }}
      (App (Val (cm @!! go.GoType.PointerType ConcurrencyMgr.ty @!! go!"SLock")) (Val #blk))
    {{ (ok : Bool), RET #ok;
        if ok then
          match locks !! blk with
          | none => ownConcurrencyMgr cm γ R (<[blk := .slock]> locks) ∗ R blk slockFrac
          | some _ => ownConcurrencyMgr cm γ R locks
        else ownConcurrencyMgr cm γ R locks }}

end spec

end Perennial
