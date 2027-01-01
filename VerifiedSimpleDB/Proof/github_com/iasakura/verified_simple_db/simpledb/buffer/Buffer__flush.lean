/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.flush`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__flush
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Write
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Flush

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

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.wp_proof
    (wp_Flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.spec (GF := GF) (hG := hG))
    (wp_Write : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.spec (GF := GF) (hG := hG) := fun bm γ dir logfile bufs σ i s Hwf hi => by
  wp_start as HR
  icases ownBufferMgr_open hi $$ HR with ⟨-, Hb, Havail, Hblocks, Hflushed, Hpinned, HR⟩
  icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk,
    Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩
  icases isBuffer_open _ _ _ _ _ $$ Hfields with ⟨%fm, %lm, #fm, #lm, #contents, #HisFm, #HisLm,
    #Hinv⟩

  have havail : ∀ fl, W64 (((σ.flush i s fl).available : Nat) : Int) = W64 σ.available := fun fl => by
    have := available_set (s := s) s.clean hi
    exact congrArg (fun n : Nat => W64 n) (Nat.add_right_cancel this)
  wp_auto
  wp_if_destruct
  · -- the page has not changed
    iapply HΦ $$ %σ.flushed
    isplitl
    · iapply HR $$ %(σ.flush i s σ.flushed) %s.clean %_ %_ %_ []
        [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail Hblocks Hflushed Hpinned
      · ipureintro; exact ⟨rfl, rfl, havail _, rfl, rfl⟩
      · iapply (ownBuffer_open _ _ _ _).2
        rw [Hif, Hwf.lsn _ _ hi Hif]
        simp only [BufferState.clean]
        iexists p, blk1
        iframe Hfields Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
        isplitr
        · ipureintro; exact Hblkeq
        · ileft; ipureintro; trivial
    · ipureintro
      exact ⟨Hwf.flush hi (fun _ h => h) (fun _ _ h => .inl h) (fun _ _ h => absurd Hif h),
        fun _ h => h⟩
  · obtain ⟨blk, hblk⟩ : ∃ blk, s.blk = some blk := by
      cases h : s.blk with
      | some blk => exact ⟨blk, rfl⟩
      | none => exact absurd (Hwf.unassigned _ _ hi h).2 Hif
    obtain rfl := (Hblkeq _ hblk).symm
    obtain ⟨h, hh, Hs⟩ := Hwf.holds _ _ _ hi hblk
    obtain ⟨vs, v, rfl, hpage, -⟩ := Hs.page
    icases Hlog with (%h0 | #Hlsn')
    · exact absurd h0 Hif
    wp_apply wp_Flush $$ [$HisLm $Hlsn'] as #Hdurable
    wp_apply wp_Write $$ [$HisFm $Hpage]
    · ipureintro; exact Hwf.page_length _ _ hi
    -- the write, with the file from the invariant
    rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
    imod inv_acc_timeless (E := ⊤) (N := bufN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
    unfold bufferDiskInv
    icases HI with ⟨%d, %flushed, %blocks, %sizes, HI⟩
    iNamedSuffix HI "_i"
    ihave %Heqf := monoListAuthOwn_agree $$ Hflushed Hflushed_i
    obtain ⟨-, rfl⟩ := Heqf
    ihave %Heqb := ghostMapAuth_agree $$ Hblocks Hblocks_i
    subst Heqb
    obtain ⟨h0, hh0⟩ := Hwf.written _ _ hh
    obtain ⟨hD, _, v0, -, hb0, -⟩ := Hdisk_i _ _ hh0
    icases (diskFiles_take _ _ d _ _ hD).1 $$ Hfiles_i with ⟨Hfile, Hfiles_i⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _
    iframe Hfile
    isplitr
    · ipureintro; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hb0).1
    iintro Hfile
    imod Hmask
    ihave Hfiles_i := diskFiles_put _ _ d _ _ _ hD $$ [$Hfile $Hfiles_i]
    ihave #Hversions := isDurable_versions Hs Hif $$ Hdurable Hlogs_i
    imod monoList_update_halves _ _ _ (σ.flushed ++ [(blk, vs ++ [v])]) (List.prefix_append ..)
      $$ Hflushed Hflushed_i with ⟨Hflushed, Hflushed_i⟩
    have hprefix : ∀ h', (blk, h') ∈ σ.flushed → h' <+: vs ++ [v] := fun h' hf => by
      obtain ⟨_, hh', hp⟩ := Hwf.flushed _ _ hf
      rw [hh] at hh'
      exact Option.some.inj hh' ▸ hp
    imod HcloseI $$ [Hfiles_i Hflushed_i Hblocks_i Hsizes_i]
    · iexists _, _, _, _
      iframe Hfiles_i Hflushed_i Hblocks_i Hsizes_i
      isplitr
      · ipureintro; rw [hpage]; exact Hdisk_i.write hh0 hprefix
      isplitr
      · ipureintro
        intro blk' h' hf
        rcases List.mem_append.mp hf with hf | hf
        · exact Hwritten_i _ _ hf
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hf)
          exact ⟨_, hh, List.prefix_rfl⟩
      isplitl
      · iapply BigSepL.bigSepL_snoc.2
        iframe #
      · ipureintro; rw [hpage]; exact Hlengths_i.write _ hb0
    imodintro
    iintro Hpage
    wp_auto
    iapply HΦ $$ %(σ.flushed ++ [(blk, vs ++ [v])])
    isplitl
    · iapply HR $$ %(σ.flush i s (σ.flushed ++ [(blk, vs ++ [v])])) %s.clean %_ %_ %_ []
        [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail Hblocks Hflushed Hpinned
      · ipureintro; exact ⟨rfl, rfl, havail _, rfl, rfl⟩
      · iapply (ownBuffer_open _ _ _ _).2
        simp only [BufferState.clean]
        iexists p, blk
        iframe Hfields Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
        isplitr
        · ipureintro; exact Hblkeq
        · ileft; ipureintro; trivial
    · ipureintro
      refine ⟨Hwf.flush hi (fun _ h => List.mem_append_left _ h) (fun blk' h' hf => ?_)
        (fun blk' h' _ hb hh' => ?_), fun _ h => List.mem_append_left _ h⟩
      · rcases List.mem_append.mp hf with hf | hf
        · exact .inl hf
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hf)
          exact .inr hh
      · obtain rfl : blk = blk' := Option.some.inj (hblk.symm.trans hb)
        obtain rfl := Option.some.inj (hh.symm.trans hh')
        simp

end proof

end Perennial
