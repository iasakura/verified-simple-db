/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.undoUpdates`'s spec.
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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.recovery

/-- `rm.undoUpdates()`: the blocks that the transaction `t` has changed hold what they held before its
first change. `cs` is what they hold at the call. The transaction has not ended yet. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.undoUpdates.spec : Prop :=
  ∀ (rm : Loc) (γ : RecoveryNames) (t : w64) (old cs : GMap BlockId DiskBlock),
  (∀ blk, (cs !! blk).isSome = (old !! blk).isSome) →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isRecoveryMgr rm γ t ∗ ownTx γ t old ∗
        [∗map] blk ↦ c ∈ cs, ownContents γ blk 1 (some t) c }}
      (App (Val (rm @!! go.GoType.PointerType RecoveryMgr.ty @!! go!"undoUpdates")) (Val #()))
    {{ RET #(); ownTx γ t old ∗ [∗map] blk ↦ c ∈ old, ownContents γ blk 1 (some t) c }}

end spec

end Perennial
