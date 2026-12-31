/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.tryToPin`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__tryToPin
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__findExistingBuffer
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__chooseUnpinnedBuffer
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__assignToBlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.tryToPin.wp_proof
    (wp_findExistingBuffer : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.findExistingBuffer.spec (GF := GF) (hG := hG))
    (wp_chooseUnpinnedBuffer : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.chooseUnpinnedBuffer.spec (GF := GF) (hG := hG))
    (wp_assignToBlock : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.assignToBlock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.tryToPin.spec (GF := GF) (hG := hG) := fun bm γ dir logfile bufs σ blk Hwf => by
  wp_start as ⟨#Hpool, HR, #Hisblk⟩
  wp_auto
  wp_apply wp_findExistingBuffer $$ [$Hpool $HR] as %b ⟨HR, %Hb⟩
  -- a buffer that is assigned to the block, if there is one or one without pins
  wp_join (Q := fun v => iprop(
      (⌜v = executeVal⌝ ∗ ∃ (σ1 : BufferMgrState) (i : Nat) (s : BufferState),
        "HR" ∷ ownBufferMgr bm γ dir logfile bufs σ1 ∗ "b" ∷ b_ptr ↦ s.ptr ∗
        "bm" ∷ bm_ptr ↦ bm ∗ "blk" ∷ blk_ptr ↦ blk ∗
        "res0" ∷ «$res0_ptr» ↦ (Perennial.zero_val Loc) ∗
        "%H" ∷ ⌜σ1.Wf ∧ σ1.bufs[i]? = some s ∧ s.ptr ≠ null ∧ s.blk = some blk⌝) ∨
      (⌜v = returnVal #()⌝ ∗ ownBufferMgr bm γ dir logfile bufs σ ∗ «$res0_ptr» ↦ null)))
    with [HR b bm blk «$res0»] as H
  · have Hb := (Hb.resolve_left fun ⟨_, _, _, _, h, _⟩ => h rfl).2
    wp_apply wp_chooseUnpinnedBuffer _ _ _ _ _ _ Hwf $$ [$Hpool $HR] as %b ⟨HR, %Hc⟩
    wp_if_destruct
    · iright
      iframe HR «$res0»
    · obtain ⟨i, s, hi, rfl, hnull, hpins⟩ := Hc.resolve_left Hif
      wp_apply wp_assignToBlock _ _ _ _ _ _ _ _ blk Hwf hi hpins Hb $$ [$HR $Hisblk]
        as %σ1 %s1 ⟨HR, %H⟩
      obtain ⟨Hwf1, hi1, hptr, hblk, -⟩ := H
      ileft
      isplitr
      · ipureintro; rfl
      iexists σ1, i, s1
      rw [hptr]
      iframe HR b bm blk «$res0»
      ipureintro; exact ⟨Hwf1, hi1, hptr ▸ hnull, hblk⟩
  · obtain ⟨i, s, hi, rfl, hnull, hblk⟩ := Hb.resolve_right fun h => Hif h.1
    ileft
    isplitr
    · ipureintro; trivial
    iexists σ, i, s
    iframe HR b bm blk «$res0»
    ipureintro; exact ⟨Hwf, hi, hnull, hblk⟩
  icases H with (⟨%hv, H⟩ | ⟨%hv, HR, «$res0»⟩)
  rotate_left
  · subst hv
    wp_auto
    iapply HΦ $$ %null %σ
    iframe HR
    isplitr
    · ipureintro; exact Hwf
    · ileft; ipureintro; rfl
  subst hv
  icases H with ⟨%σ1, %i, %s, H⟩
  iNamed H
  obtain ⟨Hwf1, hi, hnull, hblk⟩ := H
  icases ownBufferMgr_open hi $$ HR with ⟨%Hmem, Hb, Havail, Hblocks, Hflushed, Hpinned, HR⟩
  icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk,
    Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩
  icases isBuffer_open _ _ _ _ _ $$ Hfields with ⟨%fm, %lm, #fm, #lm, #contents, #HisFm, #HisLm,
    #Hinv⟩

  have hlt := Hwf1.pins _ _ hi
  have havail := available_set (s := s) { s with pins := s.pins + 1 } hi
  have hle : σ1.available ≤ σ1.bufs.length := List.countP_le_length
  wp_auto
  wp_if_destruct
  · -- one more pin is not possible
    iapply HΦ $$ %null %σ1
    isplitl
    · iapply HR $$ %σ1 %s %_ %_ %_ [] [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail
        Hblocks Hflushed Hpinned
      · ipureintro; exact ⟨(set_self hi).symm, rfl, rfl, rfl, rfl⟩
      · iapply (ownBuffer_open _ _ _ _).2
        iexists p, blk1
        iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
        ipureintro; exact Hblkeq
    isplitr
    · ipureintro; exact Hwf1
    · ileft; ipureintro; rfl
  have hlt1 : s.pins + 1 < 2 ^ 64 := by word
  -- the first pin makes the buffer unavailable
  wp_join iprop(∃ n : w64,
    "Havail" ∷ bm.[BufferMgr, go!"numAvailable"] ↦ n ∗ "bm" ∷ bm_ptr ↦ bm ∗
    "%Hn" ∷ ⌜W64 ((σ1.setBuffer i { s with pins := s.pins + 1 }).available : Int) = n⌝)
    with [Havail bm] as H
  · iexists _
    iframe Havail bm
    ipureintro
    have h1 : ¬ s.pins + 1 = 0 := by omega
    have h2 : s.pins = 0 := by word
    rw [ite_eq_left h2, ite_eq_right h1] at havail
    have h3 : (σ1.setBuffer i { s with pins := s.pins + 1 }).available + 1 = σ1.available := havail
    rw [← h3]
    word
  · iexists _
    iframe Havail bm
    ipureintro
    have h1 : ¬ s.pins + 1 = 0 := by omega
    have h2 : ¬ s.pins = 0 := by word
    rw [ite_eq_right h2, ite_eq_right h1] at havail
    exact congrArg (fun n : Nat => W64 n) havail
  iNamed H
  rw [unpinnedFrac_succ hlt1, hblk]
  icases (ghostMapElem_fractional s.ptr γ.pins (some blk)).fractional _ _ |>.1 $$ Hunpinned
    with ⟨Hunpinned, Hpin⟩
  iapply HΦ $$ %s.ptr %(σ1.setBuffer i { s with pins := s.pins + 1 })
  isplitl [HR Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned Havail Hblocks Hflushed Hpinned]
  · iapply HR $$ %_ %{ s with pins := s.pins + 1 } %_ %_ %_ []
      [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail Hblocks Hflushed Hpinned
    · ipureintro; exact ⟨rfl, rfl, Hn, rfl, rfl⟩
    · iapply (ownBuffer_open _ _ _ _).2
      rw [show W64 (s.pins : Int) + W64 1 = W64 ((s.pins + 1 : Nat) : Int) by word]
      simp only [hblk]
      iexists p, blk1
      iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
      ipureintro; rw [← hblk]; exact Hblkeq
  isplitr
  · ipureintro; exact Hwf1.setPins _ hi hblk hlt1
  · iright
    iframe Hpin
    ipureintro; exact ⟨Hmem, hnull⟩

end proof

end Perennial
