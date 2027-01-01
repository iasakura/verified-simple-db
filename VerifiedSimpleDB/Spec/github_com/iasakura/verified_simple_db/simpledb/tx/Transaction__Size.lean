/-
`github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.Size`'s spec.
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

/-- `tx.Size(f)`: the number of blocks of the file `f`. If the transaction has used the size of the file
before, the result is what it knows. If `ok` is `false`, it has not got the lock. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Size.spec : Prop :=
  ∀ (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) (f : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownTransaction tx γ t v ∗ isDatabaseFile γ f }}
      (App (Val (tx @!! go.GoType.PointerType Transaction.ty @!! go!"Size")) (Val #f))
    {{ (n : w64) (ok : Bool), RET (PairV #n #ok);
        if ok then iprop(⌜∀ n', v.sizes !! f = some n' → n' = uint.nat n⌝ ∗
          ownTransaction tx γ t (v.size f (uint.nat n)))
        else ownTransaction tx γ t v }}

end spec

end Perennial
