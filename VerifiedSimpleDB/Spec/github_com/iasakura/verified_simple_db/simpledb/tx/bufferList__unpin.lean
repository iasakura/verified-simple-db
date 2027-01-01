/-
`github.com/iasakura/verified-simple-db/simpledb/tx.bufferList.unpin`'s spec.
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

/-- `bl.unpin(blk)`: the transaction gives back a pin of the block `blk`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpin.spec : Prop :=
  ∀ (bl : Loc) (γ : BufferNames) (pins : GMap BlockId Nat) (blk : BlockId),
    (pins !! blk).isSome →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownBufferList bl γ pins }}
      (App (Val (bl @!! go.GoType.PointerType bufferList.ty @!! go!"unpin")) (Val #blk))
    {{ RET #(); ownBufferList bl γ (removePin pins blk) }}

end spec

end Perennial
