/-
`github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.SetString`'s spec.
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

/-- `tx.SetString(blk, offset, s)`: `SetInt` for the string `str`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetString.spec : Prop :=
  ∀ (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) (blk : BlockId)
    (off : w64) (str : GoString),
    (v.pins !! blk).isSome →
    uint.nat off + 8 + str.length ≤ diskBlockSize →
    blk.Filename'.length + str.length + 72 ≤ diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownTransaction tx γ t v ∗ isDatabaseBlock γ blk }}
      (App (App (App (Val (tx @!! go.GoType.PointerType Transaction.ty @!! go!"SetString")) (Val #blk)) (Val #off)) (Val #str))
    {{ (ok : Bool), RET #ok;
        if ok then iprop(∃ c : DiskBlock, ⌜v.Finds blk c⌝ ∗
          ownTransaction tx γ t
            (v.write blk c (updateBytes c (uint.nat off) (encodeInt (W64 str.length) ++ str))))
        else ownTransaction tx γ t v }}

end spec

end Perennial
