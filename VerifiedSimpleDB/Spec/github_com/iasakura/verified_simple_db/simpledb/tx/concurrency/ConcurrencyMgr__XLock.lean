/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.ConcurrencyMgr.XLock`'s spec.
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

/-- `cm.XLock(blk)`: the transaction has the xlock on the block `blk`, if the result is `true`. It gets
the part of `R blk 1` that it did not have before. If the result is `false`, the transaction may
have got an slock. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.spec : Prop :=
  ∀ (cm : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R]
    (locks : GMap BlockId LockKind) (blk : BlockId),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownConcurrencyMgr cm γ R locks ∗ isBlockLock γ R blk }}
      (App (Val (cm @!! go.GoType.PointerType ConcurrencyMgr.ty @!! go!"XLock")) (Val #blk))
    {{ (ok : Bool), RET #ok;
        if ok then
          ownConcurrencyMgr cm γ R (<[blk := .xlock]> locks) ∗
            match locks !! blk with
            | none => R blk 1
            | some .slock => R blk (restFrac 1)
            | some .xlock => True
        else
          ownConcurrencyMgr cm γ R locks ∨
            ⌜locks !! blk = none⌝ ∗ ownConcurrencyMgr cm γ R (<[blk := .slock]> locks) ∗
              R blk slockFrac }}

end spec

end Perennial
