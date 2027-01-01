/-
`github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.Unpin`'s spec.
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

/-- `tx.Unpin(blk)`: the transaction gives back a pin of the block `blk`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Unpin.spec : Prop :=
  ∀ (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) (blk : BlockId),
    (v.pins !! blk).isSome →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownTransaction tx γ t v }}
      (App (Val (tx @!! go.GoType.PointerType Transaction.ty @!! go!"Unpin")) (Val #blk))
    {{ RET #(); ownTransaction tx γ t (v.unpin blk) }}

end spec

end Perennial
