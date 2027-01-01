/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.assignToBlock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__assignToBlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Read
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__flush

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

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.assignToBlock.wp_proof
    (wp_flush : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.spec (GF := GF) (hG := hG))
    (wp_Read : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.assignToBlock.spec (GF := GF) (hG := hG) := fun bm γ dir logfile bufs σ i s blk Hwf hi hpins hnone => by
  wp_start as ⟨HR, #Hisblk⟩
  wp_auto
  wp_apply wp_flush bm γ dir logfile bufs σ i s Hwf hi $$ [$HR] as %fl ⟨HR, %H⟩
  obtain ⟨Hwf1, -⟩ := H
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = σ.flush i s fl := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = s.clean := ⟨_, rfl⟩
  have hptr : s1.ptr = s.ptr := hs1 ▸ rfl
  have hpins1 : s1.pins = 0 := hs1 ▸ hpins
  have htx1 : s1.txnum = W64 0 := hs1 ▸ rfl
  have hi1 : σ1.bufs[i]? = some s1 := by
    rw [hσ1, hs1]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1
  have hnone1 : ∀ (j : Nat) (t : BufferState), σ1.bufs[j]? = some t → t.blk ≠ some blk := fun j t hj => by
    rw [hσ1] at hj
    rcases getElem?_set_some hj with ⟨-, rfl⟩ | ⟨-, hj⟩
    · exact hnone _ s hi
    · exact hnone _ _ hj
  rw [← hσ1] at Hwf1
  rw [← hσ1, ← hptr]
  clear hσ1 hs1 hi hnone Hwf
  icases ownBufferMgr_open hi1 $$ HR with ⟨-, Hb, Havail, Hblocks, Hflushed, Hpinned, HR⟩
  icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk,
    Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩
  icases isBuffer_open _ _ _ _ _ $$ Hfields with ⟨%fm, %lm, #fm, #lm, #contents, #HisFm, #HisLm,
    #Hinv⟩

  wp_auto
  wp_apply wp_Read $$ [$HisFm $Hpage]
  · ipureintro; exact Hwf1.page_length _ _ hi1
  -- the read, with the file from the invariant
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := bufN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold bufferDiskInv
  icases HI with ⟨%d, %flushed, %blocks, %sizes, HI⟩
  iNamedSuffix HI "_i"
  ihave %Heqf := monoListAuthOwn_agree $$ Hflushed Hflushed_i
  obtain ⟨-, rfl⟩ := Heqf
  unfold isBlock isFlushed
  icases Hisblk with ⟨%h0, %k, #Hidx⟩
  ihave %Hk := mono_list_auth_idx_lookup $$ Hflushed Hidx
  obtain ⟨hD, vs, v, hh, hb⟩ := Hwf1.read Hdisk_i (List.mem_of_getElem? Hk)
    fun j t hj ht => absurd ht (hnone1 _ _ hj)
  icases (diskFiles_take _ _ d _ _ hD).1 $$ Hfiles_i with ⟨Hfile, Hfiles_i⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _, _, v.contents
  iframe Hfile
  isplitr
  · ipureintro; exact hb
  iintro Hfile
  imod Hmask
  ihave Hfiles_i := (diskFiles_take _ _ d _ _ hD).2 $$ [$Hfile $Hfiles_i]
  imod HcloseI $$ [Hfiles_i Hflushed_i Hblocks_i Hsizes_i]
  · iexists d, _, _, _
    iframe Hfiles_i Hflushed_i Hlogs_i Hblocks_i Hsizes_i
    ipureintro; exact ⟨Hdisk_i, Hwritten_i, Hlengths_i⟩
  imodintro
  iintro ⟨Hpage, -⟩
  rw [hpins1, unpinnedFrac_zero]
  iapply fupd_wp
  imod ownPinned_update (some blk) $$ Hpinned Hunpinned with ⟨Hpinned, Hunpinned⟩
  imodintro
  wp_auto
  have Hwf2 := Hwf1.assign hi1 htx1 hnone1 hh
  iapply HΦ $$ %(σ1.setBuffer i { s1 with blk := some blk, page := v.contents })
    %{ s1 with blk := some blk, page := v.contents }
  isplitl
  · iapply HR $$ %_ %{ s1 with blk := some blk, page := v.contents } %_ %_ %_ []
      [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail Hblocks Hflushed Hpinned
    · ipureintro
      refine ⟨rfl, rfl, ?_, rfl, rfl⟩
      have := available_set (s := s1) { s1 with blk := some blk, page := v.contents } hi1
      exact congrArg (fun n : Nat => W64 n) (Nat.add_right_cancel this)
    · iapply (ownBuffer_open _ _ _ _).2
      simp only [hpins1, unpinnedFrac_zero, Option.isSome_some]
      iexists p, blk
      iframe Hfields Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned Hlog
      ipureintro; exact fun _ h => Option.some.inj h
  · ipureintro
    exact ⟨Hwf2, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi1).1, rfl, rfl, hpins1⟩

end proof

end Perennial
