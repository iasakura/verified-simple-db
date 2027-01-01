/-
What a crash leaves, at any step of the program after `Recover` (`recovery_crash`): a log and blocks
that the next `NewLogMgr`, `NewBufferMgr` and `Recover` take, and from which `Recover` gives every
block the contents that the committed transactions have left.

The theorem is about the files that the disk holds at one step. That a crash keeps them is not a part
of it: Perennial's Lean development has no program logic for crashes yet. Nor does it say anything
about a crash while `Recover` runs.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverLoop

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.tx.recovery

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer

section pure
variable [GooseExts]

/-- The files at a crash: the log file holds `bs`, and the files of the blocks are `d`. Since
`Recover` has left `start`, the records `rs` have reached the disk. `writes t` are the blocks that a
committed transaction `t` has changed, with their contents at its commit. `disk` are the blocks. -/
structure AtCrash (dir logfile : GoString) (bs : DiskFile) (d : DiskState) (start : Start)
    (writes : w64 → GMap BlockId DiskBlock) (rs : List LogRecord) (disk : GMap BlockId DiskBlock) :
    Prop where
  /-- `NewLogMgr` takes the log file. -/
  logFile : LogFile bs (start.logWith rs)
  /-- `NewBufferMgr` takes the blocks. -/
  blocks : ∀ blk c, disk !! blk = some c →
    dataFile dir logfile (filePath dir blk.Filename') ∧ blockOnDisk dir d blk = some c
  /-- The blocks that `Recover` has left, and those that a committed transaction has changed, are
  there. -/
  dom : ∀ blk, (start.blocks !! blk).isSome ∨ (∃ t, .commit t ∈ rs ∧ (writes t !! blk).isSome) →
    (disk !! blk).isSome
  /-- `Recover` takes both. -/
  crashed : Crashed (start.logWith rs) rs disk
  /-- `Recover` gives every block the contents that the committed transactions have left. -/
  recovered : ∀ blk c, disk !! blk = some c →
    committedBlock start.blocks writes rs blk = recoverBlock rs blk c

/-- The contents on disk of the blocks of `blocks` -/
def diskBlocks (dir : GoString) (d : DiskState) (blocks : GMap BlockId LoggedBlock) :
    GMap BlockId DiskBlock :=
  ⟨fun blk => if (blocks !! blk).isSome then blockOnDisk dir d blk else none, by
    obtain ⟨l, hl⟩ := blocks.finite
    refine ⟨l, fun blk h => hl blk ?_⟩
    split at h
    · assumption
    · cases h⟩

theorem lookup_diskBlocks (dir : GoString) (d : DiskState) (blocks : GMap BlockId LoggedBlock)
    (blk : BlockId) : diskBlocks dir d blocks !! blk =
      if (blocks !! blk).isSome then blockOnDisk dir d blk else none := rfl

/-- The log on disk, between what `Recover` has left and the whole log -/
theorem logWith_between {start : Start} {records : List LogRecord} {l : List Record}
    (h1 : start.log <+: l) (h2 : l <+: start.logWith records) :
    ∃ rs, rs <+: records ∧ l = start.logWith rs := by
  obtain ⟨l', rfl⟩ := h1
  have h := (List.prefix_append_right_inj _).mp h2
  refine ⟨records.take l'.length, List.take_prefix _ _, ?_⟩
  rw [Start.logWith, List.map_take, ← List.prefix_iff_eq_take.mp h]

theorem RecoveryState.Wf.atCrash {σ : RecoveryState} {start : Start} (H : σ.Wf start)
    (Hr : σ.Readable start) {dir logfile : GoString} {bs : DiskFile} {d : DiskState}
    {flushed : List FlushedBlock} {rs : List LogRecord} (hrs : rs <+: σ.records)
    (hlog : LogFile bs (start.logWith rs)) (hdisk : OnDisk dir logfile d flushed)
    (hwritten : ∀ blk h b, (blk, h) ∈ flushed → σ.blocks !! blk = some b → h <+: b.versions)
    (hflushed : ∀ blk b, σ.blocks !! blk = some b → (blk, b.flushed) ∈ flushed)
    (hneed : ∀ blk h v, (blk, h) ∈ flushed → v ∈ h → v.log <+: start.logWith rs) :
    AtCrash dir logfile bs d start σ.writes rs (diskBlocks dir d σ.blocks) := by
  have key : ∀ blk b, σ.blocks !! blk = some b →
      dataFile dir logfile (filePath dir blk.Filename') ∧ ∃ v ∈ b.versions,
        blockOnDisk dir d blk = some v.contents ∧
        committedBlock start.blocks σ.writes rs blk = recoverBlock rs blk v.contents := by
    intro blk b hb
    obtain ⟨hD, vs, v, hf, hc, hall⟩ := hdisk _ _ (hflushed _ _ hb)
    have hp := hwritten _ _ _ hf hb
    exact ⟨hD, v, hp.subset (by simp), hc,
      H.recoverable _ _ hb vs v rs hp (hall _ (hflushed _ _ hb)) hrs fun v' hv' =>
        hneed _ _ _ hf hv'⟩
  have hlook : ∀ blk c, diskBlocks dir d σ.blocks !! blk = some c →
      ∃ b, σ.blocks !! blk = some b ∧ blockOnDisk dir d blk = some c := fun blk c hc => by
    rw [lookup_diskBlocks] at hc
    split at hc
    · rename_i h; exact (Option.isSome_iff_exists.mp h).imp fun _ h => ⟨h, hc⟩
    · cases hc
  have hdom : ∀ blk, (diskBlocks dir d σ.blocks !! blk).isSome = (σ.blocks !! blk).isSome := by
    intro blk
    rw [lookup_diskBlocks]
    cases hb : σ.blocks !! blk with
    | none => rfl
    | some b => obtain ⟨-, v, -, hc, -⟩ := key _ _ hb; simp [hc]
  refine ⟨hlog, ?_, fun blk h => (hdom blk).trans ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro blk c hc
    obtain ⟨b, hb, hc⟩ := hlook _ _ hc
    exact ⟨(key _ _ hb).1, hc⟩
  · rcases h with h | ⟨t, -, h⟩
    · exact Hr.blocks _ h
    · unfold RecoveryState.writes at h
      cases htx : σ.txs !! t with
      | none => rw [htx] at h; simp at h
      | some s =>
        rw [htx] at h
        cases s with
        | committed new => exact H.committed _ _ _ htx h
        | active _ _ _ | rolledBack => simp [TxState.writes] at h
  · obtain ⟨pre, hpre⟩ := Hr.checkpoint
    exact ⟨start.log, rfl, .inr ⟨pre, hpre⟩⟩
  · intro r hr
    obtain ⟨t, ht, -⟩ := H.known r (hrs.subset hr)
    exact ⟨Hr.fits r (hrs.subset hr), by rw [ht]; simp⟩
  · intro t u hu
    obtain ⟨h1, h2⟩ := H.update t u (hrs.subset hu)
    exact ⟨h1, (hdom _).trans h2⟩
  · intro blk c hc
    obtain ⟨b, hb, hc⟩ := hlook _ _ hc
    obtain ⟨-, v, hv, hc', -⟩ := key _ _ hb
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact H.length _ _ _ hb hv
  · intro blk c hc
    obtain ⟨b, hb, hc⟩ := hlook _ _ hc
    obtain ⟨-, v, hv, hc', h⟩ := key _ _ hb
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    exact h

end pure

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

/-- The files at any step of the program after `Recover`. `start` is the one of `Recover`, which has
left `start.blocks`. A transaction whose `Commit` has returned has its commit record in the log on
disk. -/
theorem recovery_crash {lm bm : Loc} {γ : RecoveryNames} {dir logfile : GoString} :
    isRecovery (GF := GF) lm bm γ dir logfile ⊢ |={⊤,∅}=>
      ∃ (bs : DiskFile) (d : DiskState) (start : Start) (writes : w64 → GMap BlockId DiskBlock)
        (rs : List LogRecord) (disk : GMap BlockId DiskBlock),
        filePath dir logfile d↦{½} bs ∗ diskFiles gooseDiskGS (Qp.half 1) d (dataFile dir logfile) ∗
        isStart γ start ∗ ⌜AtCrash dir logfile bs d start writes rs disk⌝ ∗
        ∀ (t : w64) (new : GMap BlockId DiskBlock), isCommitted γ t new -∗
          ⌜.commit t ∈ rs ∧ writes t = new⌝ := by
  unfold isRecovery
  iintro #H
  iNamed H
  ihave #HinvL : inv logN (logDiskInv γ.buffer.log (filePath dir logfile)) $$ []
  · iclear Hinv
    unfold isLogMgr isLogMgrFields
    iNamed HisLm
    iNamed Hfields
    iexact Hinv
  ihave #HinvB : inv bufN (bufferDiskInv γ.buffer dir logfile) $$ []
  · iclear Hinv
    unfold isBufferMgr
    iNamed HisBm
    iexact Hinv
  imod inv_acc_timeless (E := ⊤) (N := logN) (by simp) $$ HinvL with ⟨HL, -⟩
  imod inv_acc_timeless (E := ⊤ \ ↑logN) (N := bufN) (by unfold logN bufN; solve_ndisj) $$ HinvB
    with ⟨HB, -⟩
  imod inv_acc_timeless (E := (⊤ \ ↑logN) \ ↑bufN) (N := recN)
    (by unfold logN bufN recN; solve_ndisj) $$ Hinv with ⟨HR, -⟩
  iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
  unfold logDiskInv bufferDiskInv recoveryInv ownRecovery
  icases HL with ⟨%fb, %cb, %full, %cur, HL⟩
  iNamed HL
  irename Hdurable => HdurableL
  icases HB with ⟨%d, %flushed, %blocks, %sizes, HB⟩
  iNamed HB
  irename Hflushed => HflushedB
  irename Hblocks => HblocksB
  icases HR with ⟨%σ, %start, ⟨%Hwf, %Hread⟩, HR⟩
  iNamed HR
  -- the log on disk
  ihave %hrecs := mono_list_auth_lb_valid $$ [Hlog] Hrecs
  · unfold ownLog; iexact Hlog
  ihave %hstart := mono_list_auth_lb_valid $$ HdurableL [Hdurable]
  · unfold isDurable; iexact Hdurable
  obtain ⟨rs, hrs, hl⟩ := logWith_between hstart.2 hrecs.2
  rw [hl]
  -- the blocks on disk
  ihave %hwritten : ⌜∀ blk h b, (blk, h) ∈ flushed → σ.blocks !! blk = some b → h <+: b.versions⌝
    $$ [HblocksB Hversions]
  · iapply pure_forall.2; iintro %blk
    iapply pure_forall.2; iintro %h
    iapply pure_forall.2; iintro %b
    by_cases hb : σ.blocks !! blk = some b
    · have hv : GMap.fmap (·.versions) σ.blocks !! blk = some b.versions := by simp [hb]
      icases BigSepM.bigSepM_lookup_acc hv $$ Hversions with ⟨Hb, -⟩
      unfold ownBlock
      ihave %hlook := ghost_map_lookup $$ HblocksB Hb
      ipureintro
      intro hf _
      obtain ⟨h', hh', hp⟩ := Hwritten _ _ hf
      obtain rfl := Option.some.inj ((show blocks !! blk = some b.versions from hlook).symm.trans hh')
      exact hp
    · ipureintro; exact fun _ h => absurd h hb
  ihave %hflushed : ⌜∀ blk b, σ.blocks !! blk = some b → (blk, b.flushed) ∈ flushed⌝
    $$ [HflushedB Hflushed]
  · iapply pure_forall.2; iintro %blk
    iapply pure_forall.2; iintro %b
    by_cases hb : σ.blocks !! blk = some b
    · have hv : GMap.fmap (·.flushed) σ.blocks !! blk = some b.flushed := by simp [hb]
      icases BigSepM.bigSepM_lookup_acc hv $$ Hflushed with ⟨Hb, -⟩
      unfold isFlushed
      icases Hb with ⟨%i, Hi⟩
      ihave %hi := mono_list_auth_idx_lookup $$ HflushedB Hi
      ipureintro; exact fun _ => List.mem_of_getElem? hi
    · ipureintro; exact fun h => absurd h hb
  ihave %hneed : ⌜∀ blk h v, (blk, h) ∈ flushed → v ∈ h → v.log <+: start.logWith rs⌝
    $$ [HdurableL Hlogs]
  · iapply pure_forall.2; iintro %blk
    iapply pure_forall.2; iintro %h
    iapply pure_forall.2; iintro %v
    by_cases hf : (blk, h) ∈ flushed ∧ v ∈ h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hf.1
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf.2
      icases BigSepL.bigSepL_lookup_acc hi $$ Hlogs with ⟨Hvs, -⟩
      icases BigSepL.bigSepL_lookup_acc hj $$ Hvs with ⟨Hv, -⟩
      unfold isDurable
      ihave %hp := mono_list_auth_lb_valid $$ HdurableL Hv
      ipureintro; exact fun _ _ => hp.2
    · ipureintro; exact fun h1 h2 => absurd ⟨h1, h2⟩ hf
  have hcrash := Hwf.atCrash Hread (bs := fb ++ [cb]) hrs
    (.inr ⟨fb, cb, full, cur, rfl, hl.symm, Hblocks.1, Hblocks.2⟩) Hdisk hwritten hflushed hneed
  iexists fb ++ [cb], d, start, σ.writes, rs, _
  iframe Hfile Hfiles Hstart
  isplitr
  · ipureintro; exact hcrash
  iintro %t %new Hcommitted
  unfold isCommitted isDurable
  icases Hcommitted with ⟨%start', %rs', Hstart', Hdurable', Ht⟩
  ihave %he := isStart_agree $$ Hstart Hstart'
  subst he
  ihave %hp := mono_list_auth_lb_valid $$ HdurableL Hdurable'
  ihave %htx := ghost_map_lookup $$ Htxs Ht
  ipureintro
  have htx : σ.txs !! t = some (.committed new) := htx
  refine ⟨mem_of_logWith (fun r hr => Hread.fits r (hrs.subset hr))
    (LogRecord.fits_of_ne (by simp)) hp.2, ?_⟩
  simp only [RecoveryState.writes, htx, TxState.writes]

end steps

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
