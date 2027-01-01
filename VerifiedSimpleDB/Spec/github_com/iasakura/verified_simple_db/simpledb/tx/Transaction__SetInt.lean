/-
`github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.SetInt`'s spec.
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

/-- `tx.SetInt(blk, offset, n)`: the transaction writes the integer `n` at `off` of the block `blk`, which it
has pinned. `c` is what it finds in the block. If the result is `false`, it has not got the xlock, and
has not changed the block. The log record of the change, which has the name of the file, must fit in a
block of the log. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetInt.spec : Prop :=
  ∀ (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) (blk : BlockId)
    (off n : w64),
    (v.pins !! blk).isSome →
    uint.nat off + 8 ≤ diskBlockSize →
    blk.Filename'.length + 72 ≤ diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownTransaction tx γ t v ∗ isDatabaseBlock γ blk }}
      (App (App (App (Val (tx @!! go.GoType.PointerType Transaction.ty @!! go!"SetInt")) (Val #blk)) (Val #off)) (Val #n))
    {{ (ok : Bool), RET #ok;
        if ok then iprop(∃ c : DiskBlock, ⌜v.Finds blk c⌝ ∗
          ownTransaction tx γ t (v.write blk c (updateBytes c (uint.nat off) (encodeInt n))))
        else ownTransaction tx γ t v }}

end spec

end Perennial
