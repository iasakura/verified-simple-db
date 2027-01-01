/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.appendCheckpoint`'s spec.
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

/-- `appendCheckpoint(lm)`: a checkpoint record becomes the last record of the log. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint.spec : Prop :=
  ∀ (lm : Loc) (γ : LogNames) (dir logfile : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgr lm γ dir logfile }}
    <<{ ∀∀ recs : List Record, ownLog γ recs }>>
      (App (Val (@! appendCheckpoint)) (Val #lm)) @@ ∅
    <<{ ownLog γ (recs ++ [LogRecord.checkpoint.encode]) }>>
    {{ (lsn : w64), RET #lsn; isLSN γ lsn (recs ++ [LogRecord.checkpoint.encode]) }}

end spec

end Perennial
