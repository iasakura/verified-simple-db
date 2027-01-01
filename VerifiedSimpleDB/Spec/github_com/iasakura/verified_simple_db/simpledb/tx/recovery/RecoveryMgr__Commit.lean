/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.Commit`'s spec.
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

/-- `rm.Commit()`: the transaction `t` ends. `new` are the blocks that it has changed, with what they
hold. When `Commit` returns, the commit record is on disk, and other transactions may change the
blocks. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Commit.spec : Prop :=
  ∀ (rm : Loc) (γ : RecoveryNames) (t : w64) (old new : GMap BlockId DiskBlock),
  (∀ blk, (new !! blk).isSome = (old !! blk).isSome) →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isRecoveryMgr rm γ t ∗ ownTx γ t old ∗
        [∗map] blk ↦ c ∈ new, ownContents γ blk 1 (some t) c }}
      (App (Val (rm @!! go.GoType.PointerType RecoveryMgr.ty @!! go!"Commit")) (Val #()))
    {{ RET #(); isCommitted γ t new ∗ [∗map] blk ↦ c ∈ new, ownContents γ blk 1 none c }}

end spec

end Perennial
