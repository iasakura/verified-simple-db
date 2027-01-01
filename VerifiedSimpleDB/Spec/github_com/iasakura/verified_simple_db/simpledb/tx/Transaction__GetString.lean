/-
`github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.GetString`'s spec.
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

/-- `tx.GetString(blk, offset)`: `GetInt` for the string at `off`. The caller must know that there is one:
that the length at `off` is not too large. It can use what it knows of the database for that. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetString.spec : Prop :=
  ∀ (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) (blk : BlockId)
    (off : w64),
    (v.pins !! blk).isSome →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownTransaction tx γ t v ∗ isDatabaseBlock γ blk }}
    <<{ ∀∀ db : Database, ownDatabase γ db ∗ ⌜∀ c, (v.block blk).or (db.blocks !! blk) = some c →
        uint.nat off + 8 + uint.nat (intAt c (uint.nat off)) ≤ diskBlockSize⌝ }>>
      (App (App (Val (tx @!! go.GoType.PointerType Transaction.ty @!! go!"GetString")) (Val #blk)) (Val #off)) @@ ∅
    <<{ ownDatabase γ db }>>
    {{ (s : GoString) (ok : Bool), RET (PairV #s #ok);
        if ok then iprop(∃ c : DiskBlock, ⌜v.Finds blk c⌝ ∗
          ⌜s = bytesAt c (uint.nat off)⌝ ∗ ownTransaction tx γ t (v.read blk c))
        else ownTransaction tx γ t v }}

end spec

end Perennial
