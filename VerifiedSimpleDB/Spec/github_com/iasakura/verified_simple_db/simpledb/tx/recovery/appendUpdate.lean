/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.appendUpdate`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.recovery

/-- `appendUpdate(lm, txnum, blk, offset, old)`: the update record of the transaction `t` with the
change `u` becomes the last record of the log. It must fit in a block of the log. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate.spec : Prop :=
  ∀ (lm : Loc) (γ : LogNames) (dir logfile : GoString) (t : w64) (u : Update) (old : GoSlice)
    (dq : DFrac), (LogRecord.update t u).Fits →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgr lm γ dir logfile ∗ old ↦*{dq} u.old }}
    <<{ ∀∀ recs : List Record, ownLog γ recs }>>
      (App (App (App (App (App (Val (@! appendUpdate)) (Val #lm)) (Val #t)) (Val #u.blk)) (Val #u.offset)) (Val #old)) @@ ∅
    <<{ ownLog γ (recs ++ [(LogRecord.update t u).encode]) }>>
    {{ (lsn : w64), RET #lsn;
        isLSN γ lsn (recs ++ [(LogRecord.update t u).encode]) ∗ old ↦*{dq} u.old }}

end spec

end Perennial
