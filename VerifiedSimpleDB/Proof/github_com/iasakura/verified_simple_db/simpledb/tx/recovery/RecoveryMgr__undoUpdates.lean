/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.undoUpdates`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__undoUpdates
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Iterator
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__HasNext
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__Next
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryEnd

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.undoUpdates.wp_proof
    (wp_Iterator : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.spec (GF := GF) (hG := hG))
    (wp_HasNext : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.spec (GF := GF) (hG := hG))
    (wp_Next : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.Next.spec (GF := GF) (hG := hG))
    (wp_readLogRecord : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.spec (GF := GF) (hG := hG))
    (wp_undo : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.undoUpdates.spec (GF := GF) (hG := hG) := by
  intro rm γ t old cs hcs
  wp_start as ⟨#Hrm, Htx, Hc⟩
  unfold isRecoveryMgr isRecovery
  iNamed Hrm
  iNamed Hrec
  unfold ownTx
  icases Htx with ⟨%us, Ht⟩
  icases ownContents_versions $$ Hc with ⟨%hs, %hhs, Hv, Hw⟩
  wp_auto
  wp_apply wp_Iterator lm γ.buffer.log dir logfile $$ [$HisLm]
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  icases recoveryInv_rollback hhs hcs $$ HI Ht Hv Hw
    with ⟨%start, %rs, Hlog, HI, Ht, Hv, Hw, #Hblocks, %hrs⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hlog
  iintro Hlog
  imod Hmask
  ihave HI := HI $$ Hlog
  imod HcloseI $$ HI
  imodintro
  iintro %it ⟨Hit, -⟩
  obtain ⟨hfits, hfilter, hus, hundo⟩ := hrs
  ihave Hc := versions_ownContents hhs $$ Hv Hw
  iclear Hmask HcloseI
  wp_auto
  -- `rem`: the records to read. `us2`: the changes that are undone
  ihave HI : (∃ (rem : List LogRecord) (us1 us2 : List Update) (cs' : GMap BlockId DiskBlock),
      "Hit" ∷ isLogIterator it (start.logWith rem) ∗
      "Hc" ∷ ([∗map] blk ↦ c ∈ cs', ownContents γ blk 1 (some t) c) ∗
      "Ht" ∷ ghostMapElem γ.txs t (.own 1) (TxState.active old us none) ∗
      "%Hloop" ∷ ⌜rem <+: rs ∧ us = us1 ++ us2 ∧
        rem.filter (fun r => r.txnum = some t) = .start t :: us1.map (.update t) ∧
        ∀ blk, cs' !! blk = (cs !! blk).map (undoAll us2 blk)⌝ : IProp GF) $$ [Hit Hc Ht]
  · iexists rs, us, [], cs
    iframe Hit Hc Ht
    ipureintro
    refine ⟨List.prefix_rfl, by simp, hfilter, fun blk => ?_⟩
    cases cs !! blk <;> rfl
  wp_for HI
  obtain ⟨hrem, hus12, hfilter', hcs'⟩ := Hloop
  rcases List.eq_nil_or_concat rem with rfl | ⟨rem', r, rfl⟩
  · simp at hfilter'
  rw [List.concat_eq_append] at hrem hfilter' ⊢
  have hr := hfits r (hrem.subset (by simp))
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hr.2
  wp_apply wp_HasNext $$ [$Hit] as Hit
  rw [Start.logWith_append, decide_eq_true (by simp)]
  simp only [↓reduceIte]
  wp_auto
  wp_apply wp_Next $$ [$Hit] as %b ⟨Hit, Hb, -⟩
  wp_apply wp_readLogRecord b r hr.1 $$ [$Hb] as %v Hrecord
  ihave %hv := ownLogRecord_op $$ Hrecord
  rw [ht', Option.getD_some] at hv
  have hrem' : rem' <+: rs := (List.prefix_append _ _).trans hrem
  by_cases e : t' = t
  · subst e
    rw [decide_eq_true hv.2]
    rcases filter_concat hfilter' ht' with ⟨rfl, rfl⟩ | ⟨us1', u, rfl, rfl, hfilter''⟩
    · -- the start of the transaction: all its changes are undone
      have hop : v.op' = W64 1 := hv.1
      wp_auto
      rw [hop]
      wp_auto
      wp_for_post
      iapply HΦ
      obtain rfl : cs' = old := GMap.ext fun blk => by
        rw [hcs']
        have hd := hcs blk
        cases h1 : cs !! blk with
        | none => rw [h1] at hd; cases h2 : old !! blk with
          | none => rfl
          | some c0 => rw [h2] at hd; cases hd
        | some c => rw [h1] at hd; cases h2 : old !! blk with
          | none => rw [h2] at hd; cases hd
          | some c0 => rw [Option.map_some, ← hundo blk c0 c h2 h1, hus12]; rfl
      iframe Hc
      iexists us
      iexact Ht
    · -- a change of the transaction
      have hop : v.op' = W64 4 := hv.1
      have hu : u ∈ us := by rw [hus12]; simp
      wp_auto
      rw [hop]
      wp_auto
      rw [hop]
      wp_auto
      obtain ⟨hin, hsome⟩ := hus u hu
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hsome
      have hc : cs' !! u.blk = some (undoAll us2 u.blk c0) := by rw [hcs', hc0]; rfl
      ihave #Hblk := Hblocks $$ %u %hu
      wp_apply wp_undo bm γ.buffer dir logfile v t' t' u _ hin Ht0 $$ [$HisBm $Hblk $Hzero $Hrecord]
      imod inv_acc_timeless (E := ⊤ \ ↑bufN) (N := recN) (by unfold recN bufN; solve_ndisj) $$ Hinv
        with ⟨HI, HcloseI⟩
      icases BigSepM.bigSepM_insert_acc hc $$ Hc with ⟨Hc, Hcs⟩
      icases recoveryInv_undo hu $$ HI Ht Hc Hzero with ⟨%vs, %v0, %hv0, Hb, HI⟩
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      iexists vs, v0
      iframe Hb
      iintro Hb
      imod Hmask
      imod HI $$ Hb with ⟨HI, Ht, Hc⟩
      imod HcloseI $$ HI
      imodintro
      iintro -
      wp_auto
      wp_for_post
      iframe HΦ rm it
      iexists rem', us1', u :: us2, _
      iframe Hit Ht
      ihave Hcs := Hcs $$ Hc
      iframe Hcs
      ipureintro
      exact ⟨hrem', by rw [hus12]; simp, hfilter'', undoAll_insert hcs' hc⟩
  · -- a record of another transaction
    rw [decide_eq_false (by rw [hv.2]; exact e)]
    wp_auto
    wp_for_post
    iframe HΦ rm it
    iexists rem', us1, us2, cs'
    iframe Hit Hc Ht
    ipureintro
    refine ⟨hrem', hus12, ?_, hcs'⟩
    rwa [List.filter_append, List.filter_cons_of_neg (by simp [ht', e]), List.filter_nil,
      List.append_nil] at hfilter'

end proof

end Perennial
