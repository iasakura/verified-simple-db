/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.undo`'s spec.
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

/-- `undo(bm, r, txnum)`: the block of the change `u` gets a new version, with the bytes that the record
`r` of the change keeps. The new version needs the records `rs`, which are on disk. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (v : logRecord) (t t' : w64) (u : Update)
    (rs : List Record), u.InBlock → t ≠ W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isBufferMgr bm γ dir logfile ∗ isBlock γ u.blk ∗
        isLSN γ.log (W64 0) rs ∗ ownLogRecord v (.update t' u) }}
    <<{ ∀∀ (vs : BlockHistory) (v : BlockVersion), ownBlock γ u.blk 1 (vs ++ [v]) }>>
      (App (App (App (Val (@! undo)) (Val #bm)) (Val #v)) (Val #t)) @@ ↑bufN
    <<{ ownBlock γ u.blk 1 (vs ++ [v] ++
        [⟨updateBytes v.contents (uint.nat u.offset) u.old, t, rs⟩]) }>>
    {{ RET #(); True }}

end spec

end Perennial
