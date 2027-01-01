/-
The end of a transaction, on the ghost state of the recovery manager: what the invariant
`recoveryInv` says about all the blocks that the transaction has changed, and the step of its last
record.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverySteps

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

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

/-- The versions `hs` of the blocks end with the contents `cs`. -/
def Holds (hs : GMap BlockId BlockHistory) (cs : GMap BlockId DiskBlock) : Prop :=
  (∀ blk, (hs !! blk).isSome = (cs !! blk).isSome) ∧
  ∀ blk h c, hs !! blk = some h → cs !! blk = some c → ∃ vs v, h = vs ++ [v] ∧ v.contents = c

/-- The two parts of `ownContents`, for the blocks with the versions `hs`. -/
def ownVersions (γ : RecoveryNames) (hs : GMap BlockId BlockHistory) : IProp GF :=
  iprop([∗map] blk ↦ h ∈ hs, ownBlock γ.buffer blk (Qp.half 1) h)

def ownWriters (γ : RecoveryNames) (hs : GMap BlockId BlockHistory) (w : Option w64) : IProp GF :=
  iprop([∗map] blk ↦ _h ∈ hs, ghostMapElem γ.writers blk (.own 1) w)

/-- The blocks with the contents `cs`, and their versions. -/
theorem ownContents_versions {γ : RecoveryNames} {cs : GMap BlockId DiskBlock} {w : Option w64} :
    ([∗map] blk ↦ c ∈ cs, ownContents (GF := GF) γ blk 1 w c) ⊢
      ∃ hs : GMap BlockId BlockHistory, ⌜Holds hs cs⌝ ∗ ownVersions γ hs ∗ ownWriters γ hs w := by
  have h1 : ([∗map] blk ↦ c ∈ cs, ownContents (GF := GF) γ blk 1 w c) ⊢
      [∗map] blk ↦ c ∈ cs, ∃ h : BlockHistory, ⌜∃ vs v, h = vs ++ [v] ∧ v.contents = c⌝ ∗
        ownBlock γ.buffer blk (Qp.half 1) h ∗ ghostMapElem γ.writers blk (.own 1) w :=
    BigSepM.bigSepM_mono fun {blk c} _ => by
      unfold ownContents
      iintro ⟨%vs, %v, Hb, %hc, Hw⟩
      iexists vs ++ [v]
      iframe Hb Hw
      ipureintro; exact ⟨vs, v, rfl, hc⟩
  iintro H
  ihave H := h1 $$ H
  icases bigSepM_choose cs $$ H with ⟨%hs, %hdom, H⟩
  iexists hs
  have h2 : ([∗map] blk ↦ h ∈ hs, ∃ c, ⌜cs !! blk = some c⌝ ∗
      ⌜∃ vs v, h = vs ++ [v] ∧ v.contents = c⌝ ∗
        ownBlock (GF := GF) γ.buffer blk (Qp.half 1) h ∗ ghostMapElem γ.writers blk (.own 1) w) ⊢
      [∗map] blk ↦ h ∈ hs, ⌜∀ c, cs !! blk = some c → ∃ vs v, h = vs ++ [v] ∧ v.contents = c⌝ ∗
        ownBlock γ.buffer blk (Qp.half 1) h ∗ ghostMapElem γ.writers blk (.own 1) w :=
    BigSepM.bigSepM_mono fun {blk h} _ => by
      iintro ⟨%c, %hc, %hv, $, $⟩
      ipureintro
      intro c' hc'
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      exact hv
  ihave H := h2 $$ H
  rw [BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq]
  icases H with ⟨H1, H2, H3⟩
  ihave %hall := BigSepM.bigSepM_pure_intro $$ H1
  unfold ownVersions ownWriters
  iframe H2 H3
  ipureintro
  exact ⟨hdom, fun blk h c hh hc => hall blk h hh c hc⟩

theorem versions_ownContents {γ : RecoveryNames} {hs : GMap BlockId BlockHistory}
    {cs : GMap BlockId DiskBlock} {w : Option w64} (h : Holds hs cs) :
    ⊢ ownVersions (GF := GF) γ hs -∗ ownWriters γ hs w -∗
      [∗map] blk ↦ c ∈ cs, ownContents γ blk 1 w c := by
  unfold ownVersions ownWriters
  iintro H1 H2
  ihave H : ([∗map] blk ↦ h ∈ hs, ownBlock (GF := GF) γ.buffer blk (Qp.half 1) h ∗
      ghostMapElem γ.writers blk (.own 1) w) $$ [H1 H2]
  · rw [BigSepM.bigSepM_sep_eq]; iframe H1 H2
  icases (BigSepM.bigSepM_impl_strong (M₂ := GMap BlockId) (m₂ := cs)
    (Ψ := fun blk c => ownContents (GF := GF) γ blk 1 w c)) $$ [H] with ⟨$, -⟩
  iframe H
  imodintro
  iintro %blk %c H %hc
  have hc : cs !! blk = some c := hc
  have hd := h.1 blk
  rw [hc] at hd
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨vs, v, rfl, hv⟩ := h.2 _ _ _ hh' hc
  have he : Std.PartialMap.get? hs blk = some (vs ++ [v]) := hh'
  rw [he]
  simp only [Option.elim]
  icases H with ⟨Hb, Hw⟩
  unfold ownContents
  iexists vs, v
  iframe Hb Hw
  ipureintro; exact hv

/-- The invariant has the same versions. -/
theorem ownRecovery_versions {γ : RecoveryNames} {σ : RecoveryState} {start : Start}
    {hs : GMap BlockId BlockHistory} {w : Option w64} :
    ⊢ ownRecovery (GF := GF) γ σ start -∗ ownVersions γ hs -∗ ownWriters γ hs w -∗
      ⌜∀ blk h, hs !! blk = some h →
        ∃ b : LoggedBlock, σ.blocks !! blk = some b ∧ b.versions = h ∧ b.writer = w⌝ := by
  iintro H H1 H2
  rw [show (∀ blk h, hs !! blk = some h → ∃ b : LoggedBlock, σ.blocks !! blk = some b ∧
      b.versions = h ∧ b.writer = w) = (∀ p : BlockId × BlockHistory, hs !! p.1 = some p.2 →
      ∃ b : LoggedBlock, σ.blocks !! p.1 = some b ∧ b.versions = p.2 ∧ b.writer = w) from
    propext ⟨fun h p => h p.1 p.2, fun h blk h' => h (blk, h')⟩]
  iapply pure_forall.2
  iintro %p
  by_cases hp : hs !! p.1 = some p.2
  · unfold ownVersions ownWriters
    icases BigSepM.bigSepM_lookup_acc hp $$ H1 with ⟨Hb, -⟩
    icases BigSepM.bigSepM_lookup_acc (Φ := fun blk _ => ghostMapElem (GF := GF) γ.writers blk
      (.own 1) w) hp $$ H2 with ⟨Hw, -⟩
    ihave %h := ownRecovery_block $$ H Hb Hw
    ipureintro; exact fun _ => h
  · ipureintro; exact fun h => absurd h hp

/-- The versions as `FlushAll` takes them: in a list. -/
theorem ownVersions_toList {γ : RecoveryNames} {hs : GMap BlockId BlockHistory} :
    ownVersions (GF := GF) γ hs ⊣⊢
      [∗list] m ∈ Std.toList (M := GMap BlockId) hs, ownBlock γ.buffer m.1 (Qp.half 1) m.2 := by
  unfold ownVersions
  exact BigSepM.bigSepM_toList

theorem flushed_toList {γ : RecoveryNames} {hs : GMap BlockId BlockHistory} :
    ([∗list] m ∈ Std.toList (M := GMap BlockId) hs, ownBlock (GF := GF) γ.buffer m.1 (Qp.half 1) m.2 ∗
      isFlushed γ.buffer m.1 m.2) ⊢
      ownVersions γ hs ∗ □ [∗map] blk ↦ h ∈ hs, isFlushed γ.buffer blk h := by
  unfold ownVersions
  refine (BigSepM.bigSepM_toList (Φ := fun blk h => iprop(ownBlock (GF := GF) γ.buffer blk
    (Qp.half 1) h ∗ isFlushed γ.buffer blk h))).2.trans ?_
  rw [BigSepM.bigSepM_sep_eq]
  iintro ⟨$, #H⟩
  imodintro
  iexact H

/-- The last changes of the blocks that the transaction `t` has changed are its own. -/
theorem recoveryInv_changed {γ : RecoveryNames} {t : w64} {old : GMap BlockId DiskBlock}
    {us : List Update} {hs : GMap BlockId BlockHistory} {w : Option w64}
    (hdom : ∀ blk, (hs !! blk).isSome = (old !! blk).isSome) :
    ⊢ recoveryInv (GF := GF) γ -∗ ghostMapElem γ.txs t (.own 1) (TxState.active old us none) -∗
      ownVersions γ hs -∗ ownWriters γ hs w -∗
      ⌜∀ blk h, hs !! blk = some h → ∃ vs v, h = vs ++ [v] ∧ v.tx = t⌝ := by
  unfold recoveryInv
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ Ht H1 H2
  ihave %htx := ownRecovery_tx $$ H Ht
  ihave %hv := ownRecovery_versions $$ H H1 H2
  ipureintro
  intro blk h hh
  obtain ⟨b, hb, hbv, -⟩ := hv _ _ hh
  have HA := Hwf.active _ _ _ _ htx
  have hd := hdom blk
  rw [hh] at hd
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hd.symm
  obtain ⟨-, -, u, hu, rfl⟩ := HA.before _ _ hc
  obtain ⟨b', hb', ⟨vs, v, h1, h2⟩, -⟩ := HA.written u (by simpa using hu)
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  exact ⟨vs, v, hbv.symm.trans h1, h2⟩

/-- What a rollback needs to know: the records of the log, and that the undo of the changes of the
transaction restores what its blocks held before its first change. -/
theorem recoveryInv_rollback {γ : RecoveryNames} {t : w64} {old cs : GMap BlockId DiskBlock}
    {us : List Update} {hs : GMap BlockId BlockHistory} {w : Option w64} (hcs : Holds hs cs)
    (hdom : ∀ blk, (cs !! blk).isSome = (old !! blk).isSome) :
    ⊢ recoveryInv (GF := GF) γ -∗ ghostMapElem γ.txs t (.own 1) (TxState.active old us none) -∗
      ownVersions γ hs -∗ ownWriters γ hs w -∗
      ∃ (start : Start) (rs : List LogRecord), ownLog γ.buffer.log (start.logWith rs) ∗
        (ownLog γ.buffer.log (start.logWith rs) -∗ recoveryInv γ) ∗
        ghostMapElem γ.txs t (.own 1) (TxState.active old us none) ∗
        ownVersions γ hs ∗ ownWriters γ hs w ∗
        □ (∀ u : Update, ⌜u ∈ us⌝ → isBlock γ.buffer u.blk) ∗
        ⌜(∀ r ∈ rs, r.Fits ∧ r.txnum ≠ none) ∧
          rs.filter (fun r => r.txnum = some t) = .start t :: us.map (.update t) ∧
          (∀ u ∈ us, u.InBlock ∧ (cs !! u.blk).isSome) ∧
          ∀ blk c0 c, old !! blk = some c0 → cs !! blk = some c → undoAll us blk c = c0⌝ := by
  unfold recoveryInv
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ Ht H1 H2
  ihave %htx := ownRecovery_tx $$ H Ht
  ihave %hv := ownRecovery_versions $$ H H1 H2
  have HA := Hwf.active _ _ _ _ htx
  iexists start, σ.records
  ihave #Hblocks : □ (∀ u : Update, ⌜u ∈ us⌝ → isBlock (GF := GF) γ.buffer u.blk) $$ [H]
  · unfold ownRecovery
    iNamed H
    imodintro
    iintro %u %hu
    obtain ⟨b, hb, -⟩ := HA.written u hu
    have hf : GMap.fmap (·.flushed) σ.blocks !! u.blk = some b.flushed := by simp [hb]
    icases BigSepM.bigSepM_lookup_acc hf $$ Hflushed with ⟨#Hf, -⟩
    unfold isBlock
    iexists _
    iexact Hf
  iframe Ht H1 H2 Hblocks
  unfold ownRecovery
  iNamed H
  iframe Hlog
  isplitl
  · iintro Hlog
    iexists σ, start
    iframe Hstart Hdurable Hlog Htxs Hwriters Hversions Hflushed Hnumbers
    ipureintro; exact ⟨Hwf, Hread⟩
  ipureintro
  refine ⟨fun r hr => ⟨Hread.fits r hr, ?_⟩, by simpa using HA.records, fun u hu => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨t', h, -⟩ := Hwf.known r hr
    rw [h]; exact Option.some_ne_none _
  · exact Hwf.inBlock t u ((HA.mem_update u).mpr (List.mem_append_left _ hu))
  · rw [hdom]; exact HA.changed u (List.mem_append_left _ hu)
  · intro blk c0 c h0 hc
    have hd := hcs.1 blk
    rw [hc] at hd
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨vs, v, rfl, rfl⟩ := hcs.2 _ _ _ hh hc
    obtain ⟨b, hb, hbv, -⟩ := hv _ _ hh
    exact Hwf.undoAll htx h0 hb hbv

/-- One more change is undone. -/
theorem undoAll_insert {cs cs' : GMap BlockId DiskBlock} {us : List Update} {u : Update}
    {c : DiskBlock} (h : ∀ blk, cs' !! blk = (cs !! blk).map (undoAll us blk))
    (hc : cs' !! u.blk = some c) (blk : BlockId) :
    cs'.insert u.blk (updateBytes c (uint.nat u.offset) u.old) !! blk =
      (cs !! blk).map (undoAll (u :: us) blk) := by
  rw [GMap.lookup_insert_eq_iff]
  by_cases e : u.blk = blk
  · subst e
    rw [ite_eq_left rfl]
    rw [h] at hc
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [h0, Option.map_some]
    simp [undoAll, Update.undo]
  · rw [ite_eq_right e, h]
    cases cs !! blk with
    | none => rfl
    | some c0 => simp [undoAll, Update.undo, e]

/-- The transaction `t` ends, with the record `r`. Its blocks, which are on disk, hold `new`. -/
theorem recoveryInv_finish {γ : RecoveryNames} {t : w64} {old new : GMap BlockId DiskBlock}
    {us : List Update} {hs : GMap BlockId BlockHistory} {r : LogRecord} {s : TxState}
    (hr : (r = .commit t ∧ s = .committed new) ∨ (r = .rollback t ∧ s = .rolledBack ∧ new = old))
    (hhs : Holds hs new) (hdom : ∀ blk, (new !! blk).isSome = (old !! blk).isSome) :
    ⊢ recoveryInv (GF := GF) γ -∗ ghostMapElem γ.txs t (.own 1) (TxState.active old us none) -∗
      ownVersions γ hs -∗ □ ([∗map] blk ↦ h ∈ hs, isFlushed γ.buffer blk h) -∗
      ownWriters γ hs (some t) -∗
      ∃ (start : Start) (rs : List LogRecord), ownLog γ.buffer.log (start.logWith rs) ∗
        isStart γ start ∗
        (ownLog γ.buffer.log (start.logWith rs ++ [r.encode]) ==∗
          recoveryInv γ ∗ ghostMapElem γ.txs t (.own 1) s ∗ ownVersions γ hs ∗
          ownWriters γ hs none) := by
  unfold recoveryInv
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ Ht H1 #Hflushed' H2
  ihave %htx := ownRecovery_tx $$ H Ht
  ihave %hv := ownRecovery_versions $$ H H1 H2
  unfold ownRecovery
  iNamed H
  iexists start, σ.records
  iframe Hlog Hstart
  iintro Hlog
  imod ghost_map_update s $$ Htxs Ht with ⟨Htxs, Ht⟩
  have hfits : r.Fits := by
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact LogRecord.fits_of_ne (by simp)
  have hnew : ∀ blk c b vs v, new !! blk = some c → σ.blocks !! blk = some b →
      b.versions = vs ++ [v] → v.contents = c := by
    intro blk c b vs v hc hb hbv
    have hd := hhs.1 blk
    rw [hc] at hd
    obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨b', hb', hbv', -⟩ := hv _ _ hh
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨vs', v', rfl, rfl⟩ := hhs.2 _ _ _ hh hc
    rw [(List.append_singleton_inj.mp (hbv.symm.trans hbv')).2]
  have hdom' : ∀ blk, (hs !! blk).isSome = (old !! blk).isSome := fun blk =>
    (hhs.1 blk).trans (hdom blk)
  have hblocks : ∀ blk, (endBlocks old σ.blocks !! blk).isSome = (σ.blocks !! blk).isSome := by
    intro blk; rw [lookup_endBlocks]; split <;> simp
  have hversions : GMap.fmap (·.versions) (endBlocks old σ.blocks) =
      GMap.fmap (·.versions) σ.blocks := by
    refine GMap.ext fun blk => ?_
    rw [GMap.lookup_fmap, GMap.lookup_fmap, lookup_endBlocks]
    split
    · rw [Option.map_map]; rfl
    · rfl
  have hwriters : GMap.fmap (fun _ : BlockHistory => (none : Option w64)) hs ∪
      GMap.fmap (·.writer) σ.blocks = GMap.fmap (·.writer) (endBlocks old σ.blocks) := by
    refine GMap.ext fun blk => ?_
    rw [GMap.lookup_union, GMap.lookup_fmap, GMap.lookup_fmap, GMap.lookup_fmap, lookup_endBlocks,
      ← hdom' blk]
    cases hh : hs !! blk with
    | none => simp
    | some h =>
      obtain ⟨b, hb, -⟩ := hv _ _ hh
      simp [hb]
  unfold ownWriters
  have hfm : ∀ w : Option w64, ([∗map] blk ↦ w' ∈ GMap.fmap (fun _ : BlockHistory => w) hs,
      ghostMapElem (GF := GF) γ.writers blk (.own 1) w') ⊣⊢
      [∗map] blk ↦ _h ∈ hs, ghostMapElem γ.writers blk (.own 1) w := fun w => bigSepM_fmap _ _ _
  ihave H2 := (hfm (some t)).2 $$ H2
  imod ghost_map_update_big _ (GMap.fmap (fun _ : BlockHistory => (none : Option w64)) hs) ?_
    $$ Hwriters H2 with ⟨Hwriters, H2⟩
  · refine GMap.ext fun blk => ?_
    simp only [GMap.domSet, GMap.lookup_fmap, Option.map_map]; rfl
  rw [hwriters]
  ihave H2 := (hfm none).1 $$ H2
  imodintro
  iframe Ht H1 H2
  iexists ⟨σ.records ++ [r], σ.txs.insert t s, endBlocks old σ.blocks⟩, start
  isplitr
  · ipureintro
    exact ⟨Hwf.finish htx hr hdom hnew, Hread.append hfits hblocks⟩
  rw [Start.logWith_append, hversions]
  iframe Hstart Hdurable Hlog Htxs Hwriters Hversions
  isplitr
  · iapply BigSepM.bigSepM_forall.2
    iintro %blk %h %hh
    have hh : GMap.fmap (·.flushed) (endBlocks old σ.blocks) !! blk = some h := hh
    rw [GMap.lookup_fmap, lookup_endBlocks, ← hdom' blk] at hh
    cases hs' : hs !! blk with
    | none =>
      have hf : GMap.fmap (·.flushed) σ.blocks !! blk = some h := by
        rw [GMap.lookup_fmap]; simpa [hs'] using hh
      iapply BigSepM.bigSepM_lookup (Φ := fun blk h => isFlushed (GF := GF) γ.buffer blk h) hf
        $$ Hflushed
    | some h' =>
      obtain ⟨b, hb, hbv, -⟩ := hv _ _ hs'
      have : h' = h := by simpa [hs', hb, hbv] using hh
      subst this
      iapply BigSepM.bigSepM_lookup (Φ := fun blk h => isFlushed (GF := GF) γ.buffer blk h) hs'
        $$ Hflushed'
  · iapply BigSepM.bigSepM_insert_exist_elim (Φ := fun t _ => unusedTx (GF := GF) γ t) htx .rfl
      $$ Hnumbers

end steps

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
