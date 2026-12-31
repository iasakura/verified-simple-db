/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.NewLockTable`'s spec.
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

/-- `NewLockTable()`: a lock table without locks. The caller says what the locks will protect: `R`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable.spec : Prop :=
  ∀ (R : BlockId → Qp → IProp GF) [LockResource R],
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! NewLockTable)) (Val #()))
    {{ (lt : Loc) (γ : LockTableNames), RET #lt; isLockTable lt γ R }}

end spec

end Perennial
