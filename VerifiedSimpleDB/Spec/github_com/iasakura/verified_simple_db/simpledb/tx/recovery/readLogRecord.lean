/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.readLogRecord`'s spec.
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

/-- `readLogRecord(b)`: the record `r` whose bytes are in the slice `b`, which it takes. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.spec : Prop :=
  ∀ (b : GoSlice) (r : LogRecord), r.Fits →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* r.encode }}
      (App (Val (@! readLogRecord)) (Val #b))
    {{ (v : logRecord), RET #v; ownLogRecord v r }}

end spec

end Perennial
