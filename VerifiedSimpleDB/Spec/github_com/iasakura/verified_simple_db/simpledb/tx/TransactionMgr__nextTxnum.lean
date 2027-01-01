/-
`github.com/iasakura/verified-simple-db/simpledb/tx.TransactionMgr.nextTxnum`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery
open github_com.iasakura.verified_simple_db.simpledb.tx

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx

/-- `tm.nextTxnum()`: a number that no transaction has had since `NewTransactionMgr`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.nextTxnum.spec : Prop :=
  ∀ (tm : Loc) (γ : TxNames),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isTransactionMgr tm γ }}
      (App (Val (tm @!! go.GoType.PointerType TransactionMgr.ty @!! go!"nextTxnum")) (Val #()))
    {{ (t : w64), RET #t; ⌜t ≠ W64 0⌝ ∗ unusedTx γ.recovery t }}

end spec

end Perennial
