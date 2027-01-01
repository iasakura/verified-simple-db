/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.Recover`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverLoop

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

/-- `Recover(lm, bm)`, after a start of the program: each block gets the contents `recoverBlock recs blk c`
if it held `c`. `recs` are the records of the log after its last checkpoint. From then on,
transactions can change the blocks. Their numbers start from 1 again. `start` records the contents of
the blocks, for `recovery_crash`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover.spec : Prop :=
  ∀ (lm bm : Loc) (γ : BufferNames) (dir logfile : GoString) (log : List Record)
    (recs : List LogRecord) (disk : GMap BlockId DiskBlock), Crashed log recs disk →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgr lm γ.log dir logfile ∗
        isBufferMgr bm γ dir logfile ∗ ownLog γ.log log ∗ isLSN γ.log (W64 0) log ∗
        [∗map] blk ↦ c ∈ disk, ownBlock γ blk 1 [.initial c] ∗ isFlushed γ blk [.initial c] }}
      (App (App (Val (@! Recover)) (Val #lm)) (Val #bm))
    {{ (γr : RecoveryNames) (start : Start), RET #(); ⌜γr.buffer = γ⌝ ∗
        isRecovery lm bm γr dir logfile ∗ ownNumbers γr 1 ∗ isStart γr start ∗
        ⌜∀ blk, start.blocks !! blk = (disk !! blk).map (recoverBlock recs blk)⌝ ∗
        [∗map] blk ↦ c ∈ disk, ownContents γr blk 1 none (recoverBlock recs blk c) }}

end spec

end Perennial
