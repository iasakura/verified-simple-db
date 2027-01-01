/-
`Recover`, without the program: what it finds after a start, its loop over the records of the log,
and the ghost state that it makes.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryEnd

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

/-- What `Recover` finds after a start: the log, whose records after its last checkpoint are `recs`,
and the blocks, which hold `disk`. -/
structure Crashed (log : List Record) (recs : List LogRecord) (disk : GMap BlockId DiskBlock) :
    Prop where
  /-- The first start finds an empty log, without a checkpoint. -/
  log : ∃ pre, log = pre ++ recs.map LogRecord.encode ∧
    (pre = [] ∨ ∃ pre', pre = pre' ++ [LogRecord.checkpoint.encode])
  records : ∀ r ∈ recs, r.Fits ∧ r.txnum ≠ none
  update : ∀ t u, .update t u ∈ recs → u.InBlock ∧ (disk !! u.blk).isSome
  length : ∀ blk c, disk !! blk = some c → c.length = diskBlockSize

/-- The loop of `Recover`. It has read the records `recs` from the last one to the first one, but for
`rem`. `fins` are the ends of transactions among the records that it has read. The blocks, which held
`disk`, have the versions `hs` now. To undo the changes of `rem` gives what `Recover` has to. -/
structure Recovering (log : List Record) (recs rem fins : List LogRecord)
    (disk : GMap BlockId DiskBlock) (hs : GMap BlockId BlockHistory) : Prop where
  unread : rem <+: recs
  ends : Ends fins
  dom : ∀ blk, (hs !! blk).isSome = (disk !! blk).isSome
  blocks : ∀ blk h c, hs !! blk = some h → disk !! blk = some c → ∃ vs v, h = vs ++ [v] ∧
    recoverBlock (rem ++ fins) blk v.contents = recoverBlock recs blk c ∧
    (h = [.initial c] ∨ v.tx = W64 1)
  versions : ∀ blk h, hs !! blk = some h → ∀ v ∈ h,
    v.contents.length = diskBlockSize ∧ v.log <+: log

theorem Recovering.init {log : List Record} {recs : List LogRecord} {disk : GMap BlockId DiskBlock}
    (H : Crashed log recs disk) :
    Recovering log recs recs [] disk (GMap.fmap (fun c => [BlockVersion.initial c]) disk) where
  unread := List.prefix_rfl
  ends := fun _ h => by cases h
  dom := fun blk => by simp
  blocks := by
    intro blk h c hh hc
    rw [GMap.lookup_fmap, hc] at hh
    obtain rfl := Option.some.inj hh
    exact ⟨[], .initial c, rfl, by rw [List.append_nil]; rfl, .inl rfl⟩
  versions := by
    intro blk h hh v hv
    obtain ⟨c, rfl, hc⟩ := (GMap.lookup_fmap_Some _ _ _ _).1 hh
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨H.length _ _ hc, List.nil_prefix⟩

/-- A record that leaves the blocks as they are. -/
theorem Recovering.skip {log : List Record} {recs rem fins fins' : List LogRecord} {r : LogRecord}
    {disk : GMap BlockId DiskBlock} {hs : GMap BlockId BlockHistory}
    (H : Recovering log recs (rem ++ [r]) fins disk hs) (hfins : Ends fins')
    (h : ∀ blk c, recoverBlock (rem ++ [r] ++ fins) blk c = recoverBlock (rem ++ fins') blk c) :
    Recovering log recs rem fins' disk hs where
  unread := (List.prefix_append _ _).trans H.unread
  ends := hfins
  dom := H.dom
  blocks := by
    intro blk hi c hh hc
    obtain ⟨vs, v, rfl, h1, h2⟩ := H.blocks _ _ _ hh hc
    exact ⟨vs, v, rfl, by rw [← h1, h], h2⟩
  versions := H.versions

/-- The end of a transaction -/
theorem Recovering.finish {log : List Record} {recs rem fins : List LogRecord} {r : LogRecord}
    {t : w64} {disk : GMap BlockId DiskBlock} {hs : GMap BlockId BlockHistory}
    (H : Recovering log recs (rem ++ [r]) fins disk hs) (hr : r = .commit t ∨ r = .rollback t) :
    Recovering log recs rem (r :: fins) disk hs :=
  H.skip (fun r' h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨t, hr⟩
    · exact H.ends r' h) fun blk c => by rw [List.append_assoc]; rfl

/-- The map `finished` of `Recover` after the end of the transaction `t` -/
theorem finished_insert {m : GMap w64 Bool} {fins : List LogRecord} {r : LogRecord} {t : w64}
    (hr : r = .commit t ∨ r = .rollback t)
    (h : ∀ t', (m !! t').getD false = true ↔ Finished fins t') (t' : w64) :
    (m.insert t true !! t').getD false = true ↔ Finished (r :: fins) t' := by
  rw [GMap.lookup_insert_eq_iff]
  by_cases e : t = t'
  · subst e
    rw [ite_eq_left rfl]
    rcases hr with rfl | rfl <;> simp [Finished]
  · rw [ite_eq_right e, h]
    have e' : ¬ t' = t := fun h => e h.symm
    rcases hr with rfl | rfl <;> simp [Finished, e']

/-- The undo of a change -/
theorem Recovering.undo {log l : List Record} {recs rem fins : List LogRecord} {t : w64} {u : Update}
    {disk : GMap BlockId DiskBlock} {hs : GMap BlockId BlockHistory}
    (H : Recovering log recs (rem ++ [.update t u]) fins disk hs) (ht : ¬ Finished fins t)
    (hu : u.InBlock) (hl : l <+: log) {vs : BlockHistory} {v : BlockVersion}
    (hv : hs !! u.blk = some (vs ++ [v])) :
    Recovering log recs rem fins disk (hs.insert u.blk (vs ++ [v] ++
      [⟨updateBytes v.contents (uint.nat u.offset) u.old, W64 1, l⟩])) := by
  have key : ∀ blk c, recoverBlock (rem ++ [.update t u] ++ fins) blk c =
      recoverBlock (rem ++ fins) blk (u.undo blk c) := fun blk c => by
    rw [List.append_assoc]; exact recoverBlock_update rem H.ends u ht blk c
  refine ⟨(List.prefix_append _ _).trans H.unread, H.ends, ?_, ?_, ?_⟩
  · intro blk
    rw [GMap.lookup_insert_eq_iff]
    split
    · rename_i e; subst e; rw [← H.dom, hv]; rfl
    · exact H.dom blk
  · intro blk h c hh hc
    rw [GMap.lookup_insert_eq_iff] at hh
    split at hh
    · rename_i e; subst e
      obtain rfl := Option.some.inj hh
      obtain ⟨vs', v', he, h1, -⟩ := H.blocks _ _ _ hv hc
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp he
      refine ⟨vs ++ [v], _, rfl, ?_, .inr rfl⟩
      rw [← h1, key, Update.undo, ite_eq_left rfl]
    · rename_i e
      obtain ⟨vs', v', rfl, h1, h2⟩ := H.blocks _ _ _ hh hc
      refine ⟨vs', v', rfl, ?_, h2⟩
      rw [← h1, key, Update.undo, ite_eq_right e]
  · intro blk h hh v' hv'
    rw [GMap.lookup_insert_eq_iff] at hh
    split at hh
    · obtain rfl := Option.some.inj hh
      rcases List.mem_append.mp hv' with hv' | hv'
      · exact H.versions _ _ hv v' hv'
      · obtain rfl := List.mem_singleton.mp hv'
        have hlen := (H.versions _ _ hv v (by simp)).1
        exact ⟨by rw [← hlen]; exact updateBytes_length _ _ _ (by rw [hlen]; exact hu), hl⟩
    · exact H.versions _ _ hh v' hv'

/-- The contents of a block with the versions `h`. -/
def lastContents (h : BlockHistory) : DiskBlock := (h.getLast?.map (·.contents)).getD []

theorem lastContents_concat (vs : BlockHistory) (v : BlockVersion) :
    lastContents (vs ++ [v]) = v.contents := by simp [lastContents]

/-- After the loop -/
theorem Recovering.last {log : List Record} {recs fins : List LogRecord} {disk : GMap BlockId DiskBlock}
    {hs : GMap BlockId BlockHistory} (H : Recovering log recs [] fins disk hs) {blk : BlockId}
    {c : DiskBlock} (hc : disk !! blk = some c) :
    ∃ vs v, hs !! blk = some (vs ++ [v]) ∧ v.contents = recoverBlock recs blk c := by
  have hd := H.dom blk
  rw [hc] at hd
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨vs, v, rfl, h1, -⟩ := H.blocks _ _ _ hh hc
  refine ⟨vs, v, hh, ?_⟩
  rw [← h1, List.nil_append, recoverBlock_ends H.ends]

end pure

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

/-- The blocks that `p` selects, and the others -/
theorem bigSepM_split {K V : Type} [DecidableEq K] {Φ : K → V → IProp GF} (p : K → V → Bool)
    (m : GMap K V) : ([∗map] k ↦ x ∈ m, Φ k x) ⊣⊢
      ([∗map] k ↦ x ∈ Std.PartialMap.filter (M := GMap K) p m, Φ k x) ∗
      [∗map] k ↦ x ∈ m, if p k x then emp else Φ k x := by
  rw [BigSepM.bigSepM_filter_cond, ← BigSepM.bigSepM_sep_eq]
  refine ⟨BigSepM.bigSepM_mono fun {k x} _ => ?_, BigSepM.bigSepM_mono fun {k x} _ => ?_⟩
  · cases p k x
    · exact emp_sep.2
    · exact sep_emp.2
  · cases p k x
    · exact emp_sep.1
    · exact sep_emp.1

/-- `Recover` has changed the block with the versions `h`. -/
def changed (h : BlockHistory) : Bool :=
  match h.getLast? with
  | some v => decide (v.tx = W64 1)
  | none => false

/-- The blocks that `Recover` has changed, for `FlushAll`. -/
def changedBlocks (hs : GMap BlockId BlockHistory) : List (BlockId × BlockHistory) :=
  Std.toList (M := GMap BlockId) (Std.PartialMap.filter (M := GMap BlockId) (fun _ h => changed h) hs)

theorem changedBlocks_last {hs : GMap BlockId BlockHistory} :
    ∀ m ∈ changedBlocks hs, ∃ vs v, m.2 = vs ++ [v] ∧ v.tx = W64 1 := by
  rintro ⟨blk, h⟩ hm
  have hm := Std.toList_get.mp hm
  rw [Std.LawfulPartialMap.get?_filter] at hm
  obtain ⟨h', -, hm⟩ := Option.bind_eq_some_iff.mp hm
  split at hm
  · rename_i hc
    obtain rfl := Option.some.inj hm
    unfold changed at hc
    split at hc
    · rename_i v hv
      obtain ⟨vs, hvs⟩ := List.getLast?_eq_some_iff.mp hv
      exact ⟨vs, v, hvs, of_decide_eq_true hc⟩
    · cases hc
  · cases hm

/-- `FlushAll` writes the blocks that `Recover` has changed. The other ones are on disk. -/
theorem Recovering.flush {γ : BufferNames} {log : List Record} {recs rem fins : List LogRecord}
    {disk : GMap BlockId DiskBlock} {hs : GMap BlockId BlockHistory}
    (H : Recovering log recs rem fins disk hs) :
    ([∗map] blk ↦ h ∈ hs, ownBlock (GF := GF) γ blk 1 h) ⊢
      ([∗list] m ∈ changedBlocks hs, ownBlock γ m.1 1 m.2) ∗
      (([∗list] m ∈ changedBlocks hs, ownBlock γ m.1 1 m.2 ∗ isFlushed γ m.1 m.2) -∗
        □ ([∗map] blk ↦ c ∈ disk, isFlushed γ blk [.initial c]) -∗
        ([∗map] blk ↦ h ∈ hs, ownBlock γ blk 1 h) ∗ □ [∗map] blk ↦ h ∈ hs, isFlushed γ blk h) := by
  have hl : ∀ Φ : BlockId → BlockHistory → IProp GF, ([∗map] blk ↦ h ∈
      Std.PartialMap.filter (M := GMap BlockId) (fun _ h => changed h) hs, Φ blk h) ⊣⊢
      [∗list] m ∈ changedBlocks hs, Φ m.1 m.2 := fun Φ => BigSepM.bigSepM_toList
  iintro Hb
  icases (bigSepM_split (fun _ h => changed h) hs).1 $$ Hb with ⟨Hc, Hrest⟩
  ihave Hc := (hl _).1 $$ Hc
  iframe Hc
  iintro Hc #Hdisk
  ihave Hc := (hl fun blk h => iprop(ownBlock γ blk 1 h ∗ isFlushed γ blk h)).2 $$ Hc
  rw [BigSepM.bigSepM_sep_eq]
  icases Hc with ⟨Hc, #Hflushed⟩
  isplitl [Hc Hrest]
  · iapply (bigSepM_split (fun _ h => changed h) hs).2
    iframe Hc Hrest
  · imodintro
    iapply BigSepM.bigSepM_forall.2
    iintro %blk %h %hh
    have hh : hs !! blk = some h := hh
    have hd := H.dom blk
    rw [hh] at hd
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hd.symm
    obtain ⟨vs, v, hvs, -, h1 | h1⟩ := H.blocks _ _ _ hh hc
    · rw [h1]
      iapply BigSepM.bigSepM_lookup (Φ := fun blk c => isFlushed (GF := GF) γ blk [.initial c]) hc
        $$ Hdisk
    · have hf : Std.PartialMap.get? (M := GMap BlockId)
          (Std.PartialMap.filter (M := GMap BlockId) (fun _ h => changed h) hs) blk = some h := by
        rw [Std.LawfulPartialMap.get?_filter, show Std.PartialMap.get? (M := GMap BlockId) hs blk =
          some h from hh, Option.bind_some, ite_eq_left]
        simp [changed, hvs, h1]
      iapply BigSepM.bigSepM_lookup (Φ := fun blk h => isFlushed (GF := GF) γ blk h) hf $$ Hflushed

/-- `Recover` is done: the ghost state for the transactions. -/
theorem recoveryInv_init {γ : BufferNames} {log : List Record} {recs fins : List LogRecord}
    {disk : GMap BlockId DiskBlock} {hs : GMap BlockId BlockHistory}
    (H : Recovering log recs [] fins disk hs) :
    ⊢ ownLog (GF := GF) γ.log (log ++ [LogRecord.checkpoint.encode]) -∗
      isDurable γ.log (log ++ [LogRecord.checkpoint.encode]) -∗
      ([∗map] blk ↦ h ∈ hs, ownBlock γ blk 1 h) -∗ □ ([∗map] blk ↦ h ∈ hs, isFlushed γ blk h) ==∗
      ∃ (γr : RecoveryNames) (start : Start), ⌜γr.buffer = γ⌝ ∗ recoveryInv γr ∗ ownNumbers γr 1 ∗
        isStart γr start ∗
        ⌜∀ blk, start.blocks !! blk = (disk !! blk).map (recoverBlock recs blk)⌝ ∗
        [∗map] blk ↦ c ∈ disk, ownContents γr blk 1 none (recoverBlock recs blk c) := by
  iintro Hlog #Hdurable Hblocks #Hflushed
  obtain ⟨start, hstart⟩ : ∃ start : Start, start = ⟨log ++ [LogRecord.checkpoint.encode],
    GMap.fmap lastContents hs⟩ := ⟨_, rfl⟩
  obtain ⟨blocks, hblocks⟩ : ∃ blocks : GMap BlockId LoggedBlock,
    blocks = GMap.fmap (fun h => ⟨h, h, none⟩) hs := ⟨_, rfl⟩
  have hhs : ∀ blk h, hs !! blk = some h → ∃ vs v, h = vs ++ [v] := fun blk h hh => by
    have hd := H.dom blk
    rw [hh] at hd
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hd.symm
    obtain ⟨vs, v, hv, -⟩ := H.blocks _ _ _ hh hc
    exact ⟨vs, v, hv⟩
  have hwf : RecoveryState.Wf ⟨[], ∅, blocks⟩ start := RecoveryState.Wf.init fun blk b hb => by
    rw [hblocks] at hb
    obtain ⟨h, rfl, hh⟩ := (GMap.lookup_fmap_Some _ _ _ _).1 hb
    obtain ⟨vs, v, rfl⟩ := hhs _ _ hh
    refine ⟨rfl, rfl, ⟨vs, v, rfl, ?_⟩, fun v' hv' => ?_⟩
    · rw [hstart, GMap.lookup_fmap, hh, Option.map_some, lastContents_concat]
    · obtain ⟨h1, h2⟩ := H.versions _ _ hh v' hv'
      exact ⟨h1, h2.trans (by rw [hstart]; exact List.prefix_append _ _)⟩
  have hread : RecoveryState.Readable ⟨[], ∅, blocks⟩ start :=
    ⟨⟨log, by rw [hstart]⟩, fun _ h => absurd h List.not_mem_nil, fun blk h => by rw [hstart] at h; rw [hblocks]; simpa using h⟩
  have hholds : Holds hs (GMap.fmap lastContents hs) := by
    refine ⟨fun blk => by simp, fun blk h c hh hc => ?_⟩
    obtain ⟨vs, v, rfl⟩ := hhs _ _ hh
    rw [GMap.lookup_fmap, hh, Option.map_some, lastContents_concat] at hc
    exact ⟨vs, v, rfl, Option.some.inj hc⟩
  have hversions : GMap.fmap (·.versions) blocks = hs := GMap.ext fun blk => by
    rw [hblocks]; simp [Option.map_map, Function.comp_def]
  have hfl : GMap.fmap (·.flushed) blocks = hs := GMap.ext fun blk => by
    rw [hblocks]; simp [Option.map_map, Function.comp_def]
  have hwr : GMap.fmap (·.writer) blocks = GMap.fmap (fun _ => none) hs := GMap.ext fun blk => by
    rw [hblocks]; simp [Option.map_map, Function.comp_def]
  have hblk : ∀ blk, start.blocks !! blk = (disk !! blk).map (recoverBlock recs blk) := fun blk => by
    rw [hstart, GMap.lookup_fmap]
    cases hc : disk !! blk with
    | none =>
      have hd := H.dom blk
      rw [hc] at hd
      have hn : hs !! blk = none := Option.not_isSome_iff_eq_none.mp (by rw [hd]; simp)
      rw [hn]; rfl
    | some c =>
      obtain ⟨vs, v, hh, hv⟩ := H.last hc
      rw [hh, Option.map_some, lastContents_concat, hv]; rfl
  imod ghost_map_alloc (∅ : GMap w64 TxState) with ⟨%γtxs, Htxs, -⟩
  imod ghost_map_alloc (GMap.fmap (fun _ : BlockHistory => (none : Option w64)) hs)
    with ⟨%γwriters, Hwriters, Hw⟩
  imod ghost_map_alloc (∅ : GMap w64 Unit) with ⟨%γnumbers, Hnumbers, -⟩
  imod dghostVar_alloc start with ⟨%γstart, Hstart⟩
  imod dghostVar_persist $$ Hstart with #Hstart
  obtain ⟨γr, hγ⟩ : ∃ γr : RecoveryNames, γr = ⟨γ, γtxs, γwriters, γnumbers, γstart⟩ := ⟨_, rfl⟩
  have h2 : ([∗map] blk ↦ h ∈ hs, ownBlock (GF := GF) γ blk 1 h) ⊢
      ownVersions γr hs ∗ ownVersions γr hs := by
    subst hγ
    unfold ownVersions
    rw [← BigSepM.bigSepM_sep_eq]
    refine BigSepM.bigSepM_mono fun {blk h} _ => ?_
    unfold ownBlock
    exact (ghostMapElem_halves _ _ _).1
  icases h2 $$ Hblocks with ⟨H1, H2⟩
  ihave Hw : ownWriters γr hs none $$ [Hw]
  · subst hγ
    unfold ownWriters
    iapply (bigSepM_fmap _ _ _).1 $$ Hw
  ihave Hc := versions_ownContents hholds $$ H2 Hw
  imodintro
  iexists γr, start
  isplitr
  · ipureintro; rw [hγ]
  ihave #Hstart' : isStart γr start $$ []
  · unfold isStart; subst hγ; iexact Hstart
  iframe Hstart'
  isplitr [Hnumbers Hc]
  · unfold recoveryInv
    iexists ⟨[], ∅, blocks⟩, start
    isplitr
    · ipureintro; exact ⟨hwf, hread⟩
    unfold ownRecovery isStart
    rw [hversions, hfl, hwr, show start.logWith [] = start.log from by simp [Start.logWith]]
    subst hγ
    unfold ownVersions
    subst hstart
    iframe Hlog Hdurable Hstart Htxs Hwriters H1 Hflushed
    iapply BigSepM.bigSepM_empty.2
    itrivial
  isplitl [Hnumbers]
  · unfold ownNumbers
    subst hγ
    iexists ∅
    iframe Hnumbers
    ipureintro
    intro t ht; cases ht
  isplitr
  · ipureintro; exact hblk
  · icases (BigSepM.bigSepM_impl_strong (M := GMap BlockId) (M₂ := GMap BlockId) (m₂ := disk)
      (Ψ := fun blk c => ownContents (GF := GF) γr blk 1 none (recoverBlock recs blk c)))
      $$ [Hc] with ⟨$, -⟩
    iframe Hc
    imodintro
    iintro %blk %c H %hc
    have hc : disk !! blk = some c := hc
    obtain ⟨vs, v, hh, hv⟩ := H.last hc
    have hl : Std.PartialMap.get? (M := GMap BlockId) (GMap.fmap lastContents hs) blk =
        some v.contents := by
      show GMap.fmap lastContents hs !! blk = _
      rw [GMap.lookup_fmap, hh, Option.map_some, lastContents_concat]
    simp only [hl, ← hv, Option.elim_some]
    iexact H

end steps

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
