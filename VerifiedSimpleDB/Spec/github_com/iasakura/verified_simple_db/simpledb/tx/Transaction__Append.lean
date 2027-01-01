/-
`github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.Append`'s spec.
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

/-- `tx.Append(f)`: a block of zeros is added at the end of the file `f`, and its identifier returned. This
changes the database at one step of `Append`, not at the commit of the transaction, and a rollback does
not undo it. If `ok` is `false`, the transaction has not got the xlock, and the database does not
change. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Append.spec : Prop :=
  ∀ (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) (f : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownTransaction tx γ t v ∗ isDatabaseFile γ f }}
    <<{ ∀∀ db : Database, ownDatabase γ db }>>
      (App (Val (tx @!! go.GoType.PointerType Transaction.ty @!! go!"Append")) (Val #f)) @@ ∅
    <<{ ∃∃ (blk : BlockId) (ok : Bool),
        if ok then iprop(⌜blk.Filename' = f ∧ db.sizes !! f = some (uint.nat blk.Number')⌝ ∗
          ownDatabase γ (db.append blk))
        else ownDatabase γ db }>>
    {{ RET (PairV #blk #ok);
        if ok then iprop(isDatabaseBlock γ blk ∗ ownTransaction tx γ t (v.size f (uint.nat blk.Number' + 1)))
        else ownTransaction tx γ t v }}

end spec

end Perennial
