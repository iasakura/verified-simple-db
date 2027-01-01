/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.ConcurrencyMgr.Release`'s spec.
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

/-- `cm.Release()`: the transaction gives all its locks back, with what they protect. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.Release.spec : Prop :=
  ∀ (cm : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R]
    (locks : GMap BlockId LockKind),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownConcurrencyMgr cm γ R locks ∗
        [∗map] blk ↦ k ∈ locks, R blk k.frac }}
      (App (Val (cm @!! go.GoType.PointerType ConcurrencyMgr.ty @!! go!"Release")) (Val #()))
    {{ RET #(); ownConcurrencyMgr cm γ R ∅ }}

end spec

end Perennial
