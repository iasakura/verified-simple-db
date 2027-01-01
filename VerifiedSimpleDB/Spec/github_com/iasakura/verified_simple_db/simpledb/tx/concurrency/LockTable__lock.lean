/-
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.lock`'s spec.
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

/-- `lt.lock(blk, xlock)`: `SLock` and `XLock` in one function. `k` is the kind of the lock that the
caller asks for. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.lock.spec : Prop :=
  ∀ (lt : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R] (blk : BlockId)
    (k : LockKind),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLockTable lt γ R ∗ beforeLock γ R blk k }}
      (App (App (Val (lt @!! go.GoType.PointerType LockTable.ty @!! go!"lock")) (Val #blk)) (Val #k.isXLock))
    {{ (ok : Bool), RET #ok; if ok then afterLock γ R blk k else beforeLock γ R blk k }}

end spec

end Perennial
