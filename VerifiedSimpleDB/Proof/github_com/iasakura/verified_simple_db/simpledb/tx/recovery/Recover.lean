/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.Recover`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Iterator
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__HasNext
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__Next
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__FlushAll
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Flush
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

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover.wp_proof
    (wp_Iterator : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.spec (GF := GF) (hG := hG))
    (wp_HasNext : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.spec (GF := GF) (hG := hG))
    (wp_Next : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.Next.spec (GF := GF) (hG := hG))
    (wp_readLogRecord : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.spec (GF := GF) (hG := hG))
    (wp_undo : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.spec (GF := GF) (hG := hG))
    (wp_FlushAll : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.spec (GF := GF) (hG := hG))
    (wp_appendCheckpoint : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint.spec (GF := GF) (hG := hG))
    (wp_Flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover.spec (GF := GF) (hG := hG) := by
  intro lm bm γ dir logfile log recs disk hcrash
  wp_start as ⟨#HisLm, #HisBm, Hlog, #Hzero, Hdisk⟩
  rw [BigSepM.bigSepM_sep_eq]
  icases Hdisk with ⟨Hblocks, #Hflushed⟩
  obtain ⟨pre, hlog, hpre⟩ := hcrash.log
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := Bool)) with %finished Hm
  wp_apply wp_Iterator lm γ.log dir logfile $$ [$HisLm]
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hlog
  iintro Hlog
  imod Hmask
  imodintro
  iintro %it ⟨Hit, -⟩
  wp_auto
  ihave HI : (∃ (rem fins : List LogRecord) (hs : GMap BlockId BlockHistory) (m : GMap w64 Bool),
      "Hit" ∷ isLogIterator it (pre ++ rem.map LogRecord.encode) ∗
      "Hm" ∷ finished ↦$ m ∗
      "Hblocks" ∷ ([∗map] blk ↦ h ∈ hs, ownBlock γ blk 1 h) ∗
      "%Hloop" ∷ ⌜Recovering log recs rem fins disk hs ∧
        ∀ t, (m !! t).getD false = true ↔ Finished fins t⌝ : IProp GF) $$ [Hit Hm Hblocks]
  · iexists recs, [], GMap.fmap (fun c => [BlockVersion.initial c]) disk, ∅
    rw [hlog]
    iframe Hit Hm
    isplitl
    · iapply (bigSepM_fmap _ _ _).2 $$ Hblocks
    · ipureintro
      refine ⟨hlog ▸ .init hcrash, fun t => ?_⟩
      simp [Finished]
  wp_for HI
  obtain ⟨H, hfin⟩ := Hloop
  wp_apply wp_HasNext $$ [$Hit] as Hit
  have hcases : (rem = [] ∧ pre = []) ∨
      (rem = [] ∧ ∃ pre', pre = pre' ++ [LogRecord.checkpoint.encode]) ∨
      ∃ rem' r, rem = rem' ++ [r] := by
    rcases List.eq_nil_or_concat rem with rfl | ⟨rem', r, rfl⟩
    · exact hpre.imp (⟨rfl, ·⟩) fun h => .inl ⟨rfl, h⟩
    · exact .inr (.inr ⟨rem', r, List.concat_eq_append⟩)
  rcases hcases with h | h | h
  case' inl =>
    -- all records are read
    obtain ⟨rfl, rfl⟩ := h
    rw [List.map_nil, List.append_nil, decide_eq_false (p := ([] : List Record) ≠ []) (by simp)]
    simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true,
      ↓reduceIte]
    iclear Hit
    wp_auto
  case' inr.inl =>
    -- the last checkpoint
    obtain ⟨rfl, pre', hpre'⟩ := h
    rw [List.map_nil, List.append_nil, decide_eq_true (p := pre ≠ []) (by simp [hpre'])]
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    rw [hpre']
    wp_apply wp_Next $$ [$Hit] as %b ⟨Hit, Hb, -⟩
    wp_apply wp_readLogRecord b .checkpoint (LogRecord.fits_of_ne (by simp)) $$ [$Hb] as %v Hrecord
    ihave %hv := ownLogRecord_op $$ Hrecord
    have hop : v.op' = W64 0 := hv.1
    iclear Hrecord Hit
    rw [hop]
    wp_auto
    wp_for_post
  case inr.inr =>
    obtain ⟨rem', r, rfl⟩ := h
    have hr : r ∈ recs := H.unread.subset (by simp)
    obtain ⟨hfits, hne⟩ := hcrash.records r hr
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
    rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
      decide_eq_true (p := _ ++ [_] ≠ []) (by simp)]
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply wp_Next $$ [$Hit] as %b ⟨Hit, Hb, -⟩
    wp_apply wp_readLogRecord b r hfits $$ [$Hb] as %v Hrecord
    ihave %hv := ownLogRecord_op $$ Hrecord
    obtain ⟨hop, htx⟩ := hv
    rw [ht, Option.getD_some] at htx
    cases r with
    | checkpoint => exact absurd rfl hne
    | start t' =>
      have hop : v.op' = W64 1 := hop
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      wp_for_post
      iframe HΦ bm lm finished Hlog it
      iexists rem', fins, hs, m
      iframe Hit Hblocks Hm
      ipureintro
      refine ⟨H.skip H.ends fun blk c => ?_, hfin⟩
      rw [List.append_assoc]
      exact recoverBlock_skip_start rem' fins t' blk c
    | commit t' =>
      have hop : v.op' = W64 2 := hop
      obtain rfl : t' = t := Option.some.inj ht
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [htx]
      wp_apply wp_mapInsert $$ Hm with Hm
      wp_for_post
      iframe HΦ bm lm finished Hlog it
      iexists rem', .commit t' :: fins, hs, m.insert t' true
      iframe Hit Hblocks Hm
      ipureintro
      exact ⟨H.finish (.inl rfl), finished_insert (.inl rfl) hfin⟩
    | rollback t' =>
      have hop : v.op' = W64 3 := hop
      obtain rfl : t' = t := Option.some.inj ht
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [htx]
      wp_apply wp_mapInsert $$ Hm with Hm
      wp_for_post
      iframe HΦ bm lm finished Hlog it
      iexists rem', .rollback t' :: fins, hs, m.insert t' true
      iframe Hit Hblocks Hm
      ipureintro
      exact ⟨H.finish (.inr rfl), finished_insert (.inr rfl) hfin⟩
    | update t' u =>
      have hop : v.op' = W64 4 := hop
      obtain rfl : t' = t := Option.some.inj ht
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      rw [htx]
      wp_apply wp_map_lookup1 $$ Hm with Hm
      have hz : (m !! t').getD (zero_val Bool) = (m !! t').getD false := rfl
      by_cases hf : Finished fins t'
      · -- a change of a transaction that has ended
        rw [hz, (hfin t').mpr hf]
        simp only [Bool.not_true]
        wp_auto
        wp_for_post
        iframe HΦ bm lm finished Hlog it
        iexists rem', fins, hs, m
        iframe Hit Hblocks Hm
        ipureintro
        refine ⟨H.skip H.ends fun blk c => ?_, hfin⟩
        rw [List.append_assoc]
        exact recoverBlock_update_finished rem' u hf blk c
      · -- a change to undo
        rw [hz, Bool.eq_false_iff.mpr (mt (hfin t').mp hf)]
        simp only [Bool.not_false]
        wp_auto
        obtain ⟨hin, hsome⟩ := hcrash.update t' u hr
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp ((H.dom u.blk).trans hsome)
        obtain ⟨vs, v0, rfl, -⟩ := H.blocks _ _ _ hh hc
        ihave #Hblk : isBlock γ u.blk $$ []
        · unfold isBlock
          iexists _
          iapply BigSepM.bigSepM_lookup
            (Φ := fun blk c => isFlushed (GF := GF) γ blk [.initial c]) hc $$ Hflushed
        wp_apply wp_undo bm γ dir logfile v (W64 1) t' u log hin (by simp)
          $$ [$HisBm $Hblk $Hzero $Hrecord]
        icases BigSepM.bigSepM_insert_acc hh $$ Hblocks with ⟨Hb, Hblocks⟩
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hmask
        iexists vs, v0
        iframe Hb
        iintro Hb
        imod Hmask
        imodintro
        iintro -
        ihave Hblocks := Hblocks $$ Hb
        wp_auto
        wp_for_post
        iframe HΦ bm lm finished Hlog it
        iexists rem', fins, _, m
        iframe Hit Hblocks Hm
        ipureintro
        exact ⟨H.undo hf hin List.prefix_rfl hh, hfin⟩
  all_goals
    icases H.flush $$ Hblocks with ⟨Hchanged, Hblocks⟩
    wp_apply wp_FlushAll bm γ dir logfile (W64 1) 1 (changedBlocks hs) changedBlocks_last
      $$ [$HisBm $Hchanged] as Hchanged
    icases Hblocks $$ Hchanged Hflushed with ⟨Hblocks, #Hflushed'⟩
    wp_apply wp_appendCheckpoint lm γ.log dir logfile $$ [$HisLm]
    rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _
    iframe Hlog
    iintro Hlog
    imod Hmask
    imodintro
    iintro %lsn #Hlsn
    wp_auto
    iapply wp_fupd
    wp_apply wp_Flush lm γ.log dir logfile lsn _ $$ [$HisLm $Hlsn] as #Hdurable
    imod recoveryInv_init H $$ Hlog Hdurable Hblocks Hflushed' with
      ⟨%γr, %start, %hγ, HI, Hnumbers, #Hstart, %hblk, Hdisk⟩
    imod inv_alloc recN ⊤ (recoveryInv γr) $$ [HI] with #Hinv
    · inext; iexact HI
    imodintro
    iapply HΦ $$ %γr %start
    subst hγ
    unfold isRecovery
    iframe Hnumbers Hstart Hdisk
    isplitr
    · ipureintro; rfl
    isplitl
    · iexists log
      iframe HisLm HisBm Hinv Hzero
    · ipureintro; exact hblk

end proof

end Perennial
