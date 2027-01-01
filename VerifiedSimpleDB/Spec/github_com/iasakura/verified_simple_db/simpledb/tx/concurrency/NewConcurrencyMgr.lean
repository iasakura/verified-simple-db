/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.NewConcurrencyMgr`'s spec.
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

/-- `NewConcurrencyMgr(locktbl)`: the concurrency manager of a transaction that has no locks. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr.spec : Prop :=
  ∀ (lt : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLockTable lt γ R }}
      (App (Val (@! NewConcurrencyMgr)) (Val #lt))
    {{ (cm : Loc), RET #cm; ownConcurrencyMgr cm γ R ∅ }}

end spec

end Perennial
