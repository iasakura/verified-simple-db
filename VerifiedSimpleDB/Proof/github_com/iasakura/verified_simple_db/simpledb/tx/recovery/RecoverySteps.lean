/-
The steps of the recovery manager on its ghost state: what a change of the log or of a block needs
of the invariant `recoveryInv`, and what it gives back.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgrBase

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

theorem RecoveryState.Readable.append {σ : RecoveryState} {start : Start} (H : σ.Readable start)
    {r : LogRecord} (hr : r.Fits) {txs : GMap w64 TxState} {blocks : GMap BlockId LoggedBlock}
    (hb : ∀ blk, (blocks !! blk).isSome = (σ.blocks !! blk).isSome) :
    RecoveryState.Readable ⟨σ.records ++ [r], txs, blocks⟩ start where
  checkpoint := H.checkpoint
  fits := fun r' hr' => by
    rcases List.mem_append.mp hr' with h | h
    · exact H.fits _ h
    · rw [List.mem_singleton.mp h]; exact hr
  blocks := fun blk h => (hb blk).trans (H.blocks blk h)

theorem isSome_insert {V : Type} {blocks : GMap BlockId V} {blk : BlockId} {b : V}
    (hb : blocks !! blk = some b) (b' : V) (blk' : BlockId) :
    ((blocks.insert blk b') !! blk').isSome = (blocks !! blk').isSome := by
  rw [GMap.lookup_insert_eq_iff]
  split
  · rename_i e; subst e; rw [hb]; rfl
  · rfl

theorem RecoveryState.Readable.insert {σ : RecoveryState} {start : Start} (H : σ.Readable start)
    {txs : GMap w64 TxState} {blk : BlockId} {b : LoggedBlock} (hb : σ.blocks !! blk = some b)
    (b' : LoggedBlock) :
    RecoveryState.Readable ⟨σ.records, txs, σ.blocks.insert blk b'⟩ start where
  checkpoint := H.checkpoint
  fits := H.fits
  blocks := fun blk' h => (isSome_insert hb b' blk').trans (H.blocks blk' h)

/-- A record that is in the log up to `l` -/
theorem mem_of_logWith {start : Start} {rs rs' : List LogRecord} {r : LogRecord}
    (hfits : ∀ r ∈ rs', r.Fits) (hr : r.Fits)
    (h : start.logWith (rs ++ [r]) <+: start.logWith rs') : r ∈ rs' := by
  refine encode_mem hfits hr ?_
  unfold Start.logWith at h
  exact ((List.prefix_append_right_inj _).mp h).subset (by simp)

end pure

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

/-- A transaction starts. -/
theorem recoveryInv_begin {γ : RecoveryNames} {t : w64} :
    ⊢ recoveryInv (GF := GF) γ -∗ unusedTx γ t -∗ ∃ recs, ownLog γ.buffer.log recs ∗
      (ownLog γ.buffer.log (recs ++ [(LogRecord.start t).encode]) ==∗
        recoveryInv γ ∗ ownTx γ t ∅) := by
  unfold recoveryInv ownRecovery
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ Hunused
  iNamed H
  iexists _
  iframe Hlog
  iintro Hlog
  cases e : σ.txs !! t with
  | some s =>
    iexfalso
    icases BigSepM.bigSepM_lookup_acc (Φ := fun t _ => unusedTx (GF := GF) γ t) e $$ Hnumbers
      with ⟨Ht, -⟩
    unfold unusedTx
    ihave %hv := ghostMapElem_valid_2 $$ Ht Hunused
    exact absurd (DFrac.valid_own_op hv.1) (by have : (1 : Qp).val = 1 := rfl; grind)
  | none =>
    imod ghost_map_insert t (TxState.active ∅ [] none) e $$ Htxs with ⟨Htxs, Ht⟩
    imodintro
    isplitr [Ht]
    · iexists ⟨σ.records ++ [.start t], σ.txs.insert t (.active ∅ [] none), σ.blocks⟩, start
      isplitr
      · ipureintro
        exact ⟨Hwf.begin e, Hread.append (LogRecord.fits_of_ne (by simp)) fun _ => rfl⟩
      rw [Start.logWith_append]
      iframe Hstart Hdurable Hlog Htxs Hwriters Hversions Hflushed
      iapply (BigSepM.bigSepM_insert e).2
      iframe Hunused Hnumbers
    · unfold ownTx
      iexists []
      iexact Ht

/-- A block has the size of the blocks of the disk. -/
theorem recoveryInv_length {γ : RecoveryNames} {blk : BlockId} {q : Qp} {w : Option w64}
    {c : DiskBlock} :
    ⊢ recoveryInv (GF := GF) γ -∗ ownContents γ blk q w c -∗ ⌜c.length = diskBlockSize⌝ := by
  unfold recoveryInv ownContents
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ ⟨%vs, %v, Hb, %hc, Hw⟩
  ihave %hblk := ownRecovery_block $$ H Hb Hw
  ipureintro
  obtain ⟨b, hb, hv, -⟩ := hblk
  rw [← hc]
  exact Hwf.length _ _ v hb (by rw [hv]; simp)

theorem isRecoveryMgr_length {rm : Loc} {γ : RecoveryNames} {t : w64} {blk : BlockId} {q : Qp}
    {w : Option w64} {c : DiskBlock} :
    ⊢ isRecoveryMgr (GF := GF) rm γ t -∗ ownContents γ blk q w c ={⊤}=∗
      ⌜c.length = diskBlockSize⌝ ∗ ownContents γ blk q w c := by
  unfold isRecoveryMgr isRecovery
  iintro #Hrm Hc
  iNamed Hrm
  iNamed Hrec
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  ihave %hlen := recoveryInv_length $$ HI Hc
  imod HcloseI $$ HI
  imodintro
  iframe Hc
  ipureintro; exact hlen

/-- The ownership of a block can be divided, and put together again. -/
theorem ownContents_divide {γ : RecoveryNames} {blk : BlockId} {q1 q2 : Qp} {w : Option w64}
    {c : DiskBlock} :
    ownContents (GF := GF) γ blk (q1 + q2) w c ⊣⊢ ownContents γ blk q1 w c ∗ ownContents γ blk q2 w c := by
  have hhalf : (q1 + q2).half = q1.half + q2.half := by
    apply Subtype.ext
    show (q1.val + q2.val) / 2 = q1.val / 2 + q2.val / 2
    grind
  have h1 := fun h : BlockHistory =>
    (ghostMapElem_fractional (GF := GF) blk γ.buffer.blocks h).fractional q1.half q2.half
  have h2 := (ghostMapElem_fractional (GF := GF) blk γ.writers w).fractional q1 q2
  unfold ownContents ownBlock
  rw [hhalf]
  constructor
  · iintro ⟨%vs, %v, Hb, %hc, Hw⟩
    icases (h1 _).1 $$ Hb with ⟨Hb1, Hb2⟩
    icases h2.1 $$ Hw with ⟨Hw1, Hw2⟩
    isplitl [Hb1 Hw1]
    · iexists vs, v; iframe Hb1 Hw1; ipureintro; exact hc
    · iexists vs, v; iframe Hb2 Hw2; ipureintro; exact hc
  · iintro ⟨⟨%vs, %v, Hb1, %hc, Hw1⟩, ⟨%vs', %v', Hb2, -, Hw2⟩⟩
    ihave %he := ghostMapElem_agree $$ Hb1 Hb2
    rw [← he]
    iexists vs, v
    isplitl [Hb1 Hb2]
    · iapply (h1 _).2; iframe Hb1 Hb2
    isplitr
    · ipureintro; exact hc
    · iapply h2.2; iframe Hw1 Hw2

/-- A block that the buffer manager has added to a file. From then on, transactions can change it. -/
theorem recoveryInv_newBlock {γ : RecoveryNames} {blk : BlockId} :
    ⊢ recoveryInv (GF := GF) γ -∗ ownBlock γ.buffer blk 1 [.initial zeroBlock] -∗
      isFlushed γ.buffer blk [.initial zeroBlock] ==∗
      recoveryInv γ ∗ ownContents γ blk 1 none zeroBlock := by
  unfold recoveryInv ownRecovery
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ Hb #Hfl
  iNamed H
  cases e : σ.blocks !! blk with
  | some b =>
    iexfalso
    have hv : GMap.fmap (·.versions) σ.blocks !! blk = some b.versions := by simp [e]
    icases BigSepM.bigSepM_lookup_acc hv $$ Hversions with ⟨Hb', -⟩
    unfold ownBlock
    ihave %hval := ghostMapElem_valid_2 $$ Hb Hb'
    exact absurd (DFrac.valid_own_op hval.1) (by
      have h1 : (1 : Qp).val = 1 := rfl
      have h2 := (Qp.half 1).2
      grind)
  | none =>
    have hstart : start.blocks !! blk = none := by
      cases h : start.blocks !! blk with
      | none => rfl
      | some c => have := Hread.blocks blk (by rw [h]; rfl); rw [e] at this; cases this
    imod ghost_map_insert blk (none : Option w64) (by simp [e]) $$ Hwriters with ⟨Hwriters, Hw⟩
    unfold ownBlock
    icases (ghostMapElem_halves _ _ _).1 $$ Hb with ⟨Hb, Hb'⟩
    imodintro
    isplitr [Hb' Hw]
    · iexists ⟨σ.records, σ.txs, σ.blocks.insert blk
        ⟨[.initial zeroBlock], [.initial zeroBlock], none⟩⟩, start
      isplitr
      · ipureintro
        refine ⟨Hwf.newBlock e hstart, Hread.checkpoint, Hread.fits, fun blk' h => ?_⟩
        show ((σ.blocks.insert blk _) !! blk').isSome
        rw [GMap.lookup_insert_eq_iff]
        split
        · rfl
        · exact Hread.blocks _ h
      simp only [GMap.fmap_insert]
      iframe Hstart Hdurable Hlog Htxs Hwriters Hnumbers
      have h1 : GMap.fmap (·.versions) σ.blocks !! blk = none := by simp [e]
      have h2 : GMap.fmap (·.flushed) σ.blocks !! blk = none := by simp [e]
      isplitl
      · iapply (BigSepM.bigSepM_insert h1).2
        iframe Hb Hversions
      · iapply (BigSepM.bigSepM_insert h2).2
        iframe Hfl Hflushed
    · unfold ownContents ownBlock
      iexists [], .initial zeroBlock
      rw [List.nil_append]
      iframe Hb' Hw
      ipureintro; rfl

theorem isRecovery_isBufferMgr {lm bm : Loc} {γ : RecoveryNames} {dir logfile : GoString} :
    isRecovery (GF := GF) lm bm γ dir logfile ⊢ isBufferMgr bm γ.buffer dir logfile := by
  unfold isRecovery
  iintro H
  iNamed H
  iexact HisBm

theorem isRecovery_newBlock {lm bm : Loc} {γ : RecoveryNames} {dir logfile : GoString}
    {blk : BlockId} :
    ⊢ isRecovery (GF := GF) lm bm γ dir logfile -∗ ownBlock γ.buffer blk 1 [.initial zeroBlock] -∗
      isFlushed γ.buffer blk [.initial zeroBlock] ={⊤}=∗ ownContents γ blk 1 none zeroBlock := by
  unfold isRecovery
  iintro #Hrec Hb #Hfl
  iNamed Hrec
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  imod recoveryInv_newBlock $$ HI Hb Hfl with ⟨HI, Hc⟩
  imod HcloseI $$ HI
  imodintro
  iexact Hc

/-- The transaction `t` appends the record of a change `u`. -/
theorem recoveryInv_logUpdate {γ : RecoveryNames} {t : w64} {old : GMap BlockId DiskBlock}
    {u : Update} {w : Option w64} {c : DiskBlock} (hw : w = none ∨ w = some t) (hu : u.InBlock)
    (hold : u.old = rangeAt c (uint.nat u.offset) u.old.length) (hfits : (LogRecord.update t u).Fits) :
    ⊢ recoveryInv (GF := GF) γ -∗ ownTx γ t old -∗ ownContents γ u.blk 1 w c -∗
      ∃ recs, ownLog γ.buffer.log recs ∗
        (ownLog γ.buffer.log (recs ++ [(LogRecord.update t u).encode]) ==∗
          recoveryInv γ ∗
          ownPending γ t (old ∪ {[u.blk := c]}) u (recs ++ [(LogRecord.update t u).encode]) ∗
          ownContents γ u.blk 1 (some t) c) := by
  unfold recoveryInv ownTx ownContents
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ ⟨%us, Ht⟩ ⟨%vs, %v, Hb, %hc, Hw⟩
  subst hc
  ihave %htx := ownRecovery_tx $$ H Ht
  ihave %hblk := ownRecovery_block $$ H Hb Hw
  obtain ⟨b, hb, hv, rfl⟩ := hblk
  unfold ownRecovery
  iNamed H
  iexists _
  iframe Hlog
  iintro Hlog
  imod ghost_map_update (TxState.active (old ∪ {[u.blk := v.contents]}) us (some u)) $$ Htxs Ht
    with ⟨Htxs, Ht⟩
  imod ghost_map_update (some t) $$ Hwriters Hw with ⟨Hwriters, Hw⟩
  imodintro
  isplitr [Ht Hb Hw]
  · iexists ⟨σ.records ++ [.update t u],
      σ.txs.insert t (.active (old ∪ {[u.blk := v.contents]}) us (some u)),
      σ.blocks.insert u.blk { b with writer := some t }⟩, start
    isplitr
    · ipureintro
      exact ⟨Hwf.logUpdate htx hb hw hv hu hold, Hread.append hfits (isSome_insert hb _)⟩
    rw [Start.logWith_append]
    simp only [GMap.fmap_insert]
    rw [GMap.insert_id (GMap.fmap (·.versions) σ.blocks) u.blk b.versions (by simp [hb]),
      GMap.insert_id (GMap.fmap (·.flushed) σ.blocks) u.blk b.flushed (by simp [hb])]
    iframe Hstart Hdurable Hlog Htxs Hwriters Hversions Hflushed
    iapply BigSepM.bigSepM_insert_exist_elim (Φ := fun t _ => unusedTx (GF := GF) γ t) htx .rfl
      $$ Hnumbers
  isplitl [Ht]
  · unfold ownPending
    iexists us, start, σ.records
    iframe Ht Hstart
    ipureintro; exact (Start.logWith_append _ _ _).symm
  · iexists vs, v
    iframe Hb Hw
    ipureintro; rfl

/-- A transaction that has all of the block `blk` can change it. -/
theorem ownRecovery_write {γ : RecoveryNames} {σ : RecoveryState} {start : Start} {blk : BlockId}
    {w : Option w64} {c : DiskBlock} :
    ⊢ ownRecovery (GF := GF) γ σ start -∗ ownContents γ blk 1 w c -∗
      ∃ (b : LoggedBlock) (vs : BlockHistory) (v : BlockVersion),
        ⌜σ.blocks !! blk = some b ∧ b.versions = vs ++ [v] ∧ v.contents = c ∧ b.writer = w⌝ ∗
        ownBlock γ.buffer blk 1 (vs ++ [v]) ∗
        ∀ v' : BlockVersion, ownBlock γ.buffer blk 1 (vs ++ [v] ++ [v']) -∗
          ownRecovery γ ⟨σ.records, σ.txs,
            σ.blocks.insert blk { b with versions := b.versions ++ [v'] }⟩ start ∗
          ownContents γ blk 1 w v'.contents := by
  unfold ownContents
  iintro H ⟨%vs, %v, Hb, %hc, Hw⟩
  ihave %hblk := ownRecovery_block $$ H Hb Hw
  obtain ⟨b, hb, hv, rfl⟩ := hblk
  unfold ownRecovery
  iNamed H
  have hv' : GMap.fmap (·.versions) σ.blocks !! blk = some (vs ++ [v]) := by simp [hb, hv]
  icases BigSepM.bigSepM_insert_acc hv' $$ Hversions with ⟨Hb', Hversions⟩
  iexists b, vs, v
  isplitr
  · ipureintro; exact ⟨hb, hv, hc, rfl⟩
  unfold ownBlock
  isplitl [Hb Hb']
  · iapply (ghostMapElem_halves _ _ _).2
    iframe Hb Hb'
  iintro %v' Hb
  icases (ghostMapElem_halves _ _ _).1 $$ Hb with ⟨Hb, Hb'⟩
  isplitr [Hb' Hw]
  · simp only [GMap.fmap_insert]
    rw [GMap.insert_id (GMap.fmap (·.writer) σ.blocks) blk b.writer (by simp [hb]),
      GMap.insert_id (GMap.fmap (·.flushed) σ.blocks) blk b.flushed (by simp [hb]), hv]
    iframe Hstart Hdurable Hlog Htxs Hwriters Hflushed Hnumbers
    iapply Hversions $$ Hb
  · iexists vs ++ [v], v'
    iframe Hb' Hw
    ipureintro; rfl

/-- The log starts with the records that an LSN stands for. -/
theorem ownRecovery_lsn {γ : RecoveryNames} {σ : RecoveryState} {start : Start} {lsn : w64}
    {l : List Record} :
    ⊢ ownRecovery (GF := GF) γ σ start -∗ isLSN γ.buffer.log lsn l -∗
      ⌜l <+: start.logWith σ.records⌝ := by
  unfold ownRecovery ownLog
  iintro H #Hlsn
  iNamed H
  ihave #Hlb := isLSN_records $$ Hlsn
  ihave %h := mono_list_auth_lb_valid $$ Hlog Hlb
  ipureintro; exact h.2

/-- The transaction `t` writes the bytes `xs` over those that the record of its change `u` keeps. -/
theorem recoveryInv_write {γ : RecoveryNames} {t : w64} {old : GMap BlockId DiskBlock}
    {u : Update} {c : DiskBlock} {lsn : w64} {l : List Record} :
    ⊢ recoveryInv (GF := GF) γ -∗ ownPending γ t old u l -∗ ownContents γ u.blk 1 (some t) c -∗
      isLSN γ.buffer.log lsn l -∗
      ∃ (vs : BlockHistory) (v : BlockVersion), ⌜v.contents = c⌝ ∗
        ownBlock γ.buffer u.blk 1 (vs ++ [v]) ∗
        ∀ xs : List w8, ⌜xs.length = u.old.length⌝ -∗
          ownBlock γ.buffer u.blk 1 (vs ++ [v] ++
            [⟨updateBytes v.contents (uint.nat u.offset) xs, t, l⟩]) ==∗
          recoveryInv γ ∗ ownTx γ t old ∗
          ownContents γ u.blk 1 (some t) (updateBytes c (uint.nat u.offset) xs) := by
  unfold recoveryInv ownPending
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ ⟨%us, %start', %rs, Ht, #Hstart', %hl⟩ Hc #Hlsn
  ihave %htx := ownRecovery_tx $$ H Ht
  ihave %hprefix := ownRecovery_lsn $$ H Hlsn
  ihave %hst : ⌜start = start'⌝ $$ [H]
  · unfold ownRecovery
    iNamed H
    iapply isStart_agree $$ Hstart Hstart'
  subst hst
  icases ownRecovery_write $$ H Hc with ⟨%b, %vs, %v, %hb, Hb, H⟩
  obtain ⟨hb, hv, rfl, hw⟩ := hb
  iexists vs, v
  iframe Hb
  isplitr
  · ipureintro; rfl
  iintro %xs %hxs Hb
  icases H $$ %_ Hb with ⟨H, Hc⟩
  have HA := Hwf.active _ _ _ _ htx
  have hmem : u ∈ us ++ (some u).toList := by simp
  have hneed : LoggedBlock.Needs { b with versions := b.versions ++
      [⟨updateBytes v.contents (uint.nat u.offset) xs, t, l⟩] } start σ.records (.update t u) := by
    intro rs' h1 h2
    have h3 := h2 ⟨_, t, l⟩ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rw [hl] at h3
    exact mem_of_logWith (fun r hr => Hread.fits r (h1.subset hr))
      (Hread.fits _ ((HA.mem_update u).mpr hmem)) h3
  have Hwf1 := Hwf.write htx hmem hb hv hxs hprefix hneed
  have hb1 : (σ.blocks.insert u.blk { b with versions := b.versions ++
      [⟨updateBytes v.contents (uint.nat u.offset) xs, t, l⟩] }) !! u.blk = some _ :=
    GMap.lookup_insert _ _ _
  have Hwf2 := Hwf1.pending htx hb1 ⟨b.versions, _, rfl, rfl⟩ hneed
  unfold ownRecovery
  iNamed H
  imod ghost_map_update (TxState.active old (us ++ [u]) none) $$ Htxs Ht with ⟨Htxs, Ht⟩
  imodintro
  iframe Hc
  isplitr [Ht]
  · iexists _, start
    isplitr
    · ipureintro; exact ⟨Hwf2, Hread.insert hb _⟩
    iframe Hstart Hdurable Hlog Htxs Hwriters Hversions Hflushed
    iapply BigSepM.bigSepM_insert_exist_elim (Φ := fun t _ => unusedTx (GF := GF) γ t) htx .rfl
      $$ Hnumbers
  · unfold ownTx
    iexists _
    iexact Ht

/-- The transaction `t` writes the bytes back that it has overwritten in its change `u`. This needs no
new record, and `l` are records that were in the log before. -/
theorem recoveryInv_undo {γ : RecoveryNames} {t : w64} {old : GMap BlockId DiskBlock}
    {us : List Update} {u : Update} (hu : u ∈ us) {w : Option w64} {c : DiskBlock} {lsn : w64}
    {l : List Record} :
    ⊢ recoveryInv (GF := GF) γ -∗
      ghostMapElem γ.txs t (.own 1) (TxState.active old us none) -∗ ownContents γ u.blk 1 w c -∗
      isLSN γ.buffer.log lsn l -∗
      ∃ (vs : BlockHistory) (v : BlockVersion), ⌜v.contents = c⌝ ∗
        ownBlock γ.buffer u.blk 1 (vs ++ [v]) ∗
        (ownBlock γ.buffer u.blk 1 (vs ++ [v] ++
            [⟨updateBytes v.contents (uint.nat u.offset) u.old, t, l⟩]) ==∗
          recoveryInv γ ∗ ghostMapElem γ.txs t (.own 1) (TxState.active old us none) ∗
          ownContents γ u.blk 1 w (updateBytes c (uint.nat u.offset) u.old)) := by
  unfold recoveryInv
  iintro ⟨%σ, %start, ⟨%Hwf, %Hread⟩, H⟩ Ht Hc #Hlsn
  ihave %htx := ownRecovery_tx $$ H Ht
  ihave %hprefix := ownRecovery_lsn $$ H Hlsn
  icases ownRecovery_write $$ H Hc with ⟨%b, %vs, %v, %hb, Hb, H⟩
  obtain ⟨hb, hv, rfl, hw⟩ := hb
  iexists vs, v
  iframe Hb
  isplitr
  · ipureintro; rfl
  iintro Hb
  icases H $$ %_ Hb with ⟨H, Hc⟩
  have HA := Hwf.active _ _ _ _ htx
  obtain ⟨b', hb', -, hneed⟩ := HA.written u hu
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  have hneed' : LoggedBlock.Needs { b with versions := b.versions ++
      [⟨updateBytes v.contents (uint.nat u.offset) u.old, t, l⟩] } start σ.records (.update t u) :=
    fun rs' h1 h2 => hneed rs' h1 fun v' hv' => h2 v' (List.mem_append_left _ hv')
  have Hwf1 := Hwf.write htx (List.mem_append_left _ hu) hb hv rfl hprefix hneed'
  imodintro
  iframe Hc Ht
  iexists _, start
  iframe H
  ipureintro; exact ⟨Hwf1, Hread.insert hb _⟩

end steps

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
