/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.Append`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Append
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Append
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes zeroBlock)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Append.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Append.spec (GF := GF) (hG := hG) := fun bm γ dir logfile f n => by
  wp_start as ⟨#Hbm, Hsize⟩
  unfold isBufferMgr
  icases Hbm with ⟨%mu, %cond, %bufs, %maxWait, %γm, %fm, Hbm⟩
  iNamed Hbm
  wp_auto
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  unfold ownBufferMgr
  iNamed HR
  wp_apply wp_Append $$ [$HisFm]
  -- the write of the new block, with the file from the invariant
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := bufN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold bufferDiskInv
  icases HI with ⟨%d, %flushed, %blocks, %sizes, HI⟩
  iNamedSuffix HI "_i"
  ihave %Heqf := monoListAuthOwn_agree $$ Hflushed Hflushed_i
  obtain ⟨-, rfl⟩ := Heqf
  ihave %Heqb := ghostMapAuth_agree $$ Hblocks Hblocks_i
  subst Heqb
  unfold ownSize
  ihave %Hn := ghost_map_lookup $$ Hsizes_i Hsize
  obtain ⟨hD, hn⟩ := Hlengths_i _ _ Hn
  subst hn
  icases (diskFiles_take _ _ d _ _ hD).1 $$ Hfiles_i with ⟨Hfile, Hfiles_i⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hfile
  iintro %k ⟨%Hk, Hfile⟩
  imod Hmask
  ihave Hfiles_i := diskFiles_put _ _ d _ _ _ hD $$ [$Hfile $Hfiles_i]
  obtain ⟨blk, hblk⟩ : ∃ blk : BlockId, blk = { Filename' := f, Number' := k } := ⟨_, rfl⟩
  have hnum : uint.nat blk.Number' = (d (filePath dir blk.Filename')).length := by
    subst hblk; exact Hk.1
  have hnew : σ.blocks !! blk = none := by
    cases h : σ.blocks !! blk with
    | none => rfl
    | some h' =>
      obtain ⟨h0, hf⟩ := Hwf.written _ _ h
      exact absurd hf (Hdisk_i.fresh hnum)
  have hname : f = blk.Filename' := by subst hblk; rfl
  imod ghost_map_update ((d (filePath dir f)).length + 1) $$ Hsizes_i Hsize with ⟨Hsizes_i, Hsize⟩
  imod monoList_update_halves _ _ _ (σ.flushed ++ [(blk, [.initial zeroBlock])])
    (List.prefix_append ..) $$ Hflushed Hflushed_i with ⟨Hflushed, Hflushed_i⟩
  ihave #Hlb := monoListLbOwn_get $$ Hflushed
  ihave Hblocks := (ghostMapAuth_halves _ _).2 $$ [$Hblocks $Hblocks_i]
  imod ghost_map_insert blk [BlockVersion.initial zeroBlock] hnew $$ Hblocks with ⟨Hblocks, Hblock⟩
  icases (ghostMapAuth_halves _ _).1 $$ Hblocks with ⟨Hblocks, Hblocks_i⟩
  imod monoListLbOwn_nil (A := Record) γ.log.durable with #Hnil
  imod HcloseI $$ [Hfiles_i Hflushed_i Hblocks_i Hsizes_i]
  · iexists _, _, _, _
    iframe Hfiles_i Hflushed_i Hblocks_i Hsizes_i
    subst hblk
    isplitr
    · ipureintro; exact Hdisk_i.append zeroBlock hD hnum
    isplitr
    · ipureintro; exact (Hwf.append (b := zeroBlock) List.length_replicate hnew).flushed
    isplitl
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hlogs_i
      iapply BigSepL.bigSepL_singleton.2
      rw [show (BlockVersion.initial zeroBlock).log = [] from rfl]
      unfold isDurable
      iexact Hnil
    · ipureintro; exact Hlengths_i.append zeroBlock hD
  imodintro
  iintro -
  wp_auto
  wp_apply wp_Unlock $$ [$Hlock $Hown Hbufs Havail Hblocks Hflushed Hpinned]
  · inext
    iexists σ.append blk zeroBlock
    rw [show (σ.append blk zeroBlock).available = σ.available from rfl]
    unfold BufferMgrState.append
    iframe Hbufs Havail Hblocks Hflushed Hpinned
    ipureintro; exact ⟨Hwf.append List.length_replicate hnew, Hptrs⟩
  iapply HΦ
  subst hblk
  unfold ownBlock isFlushed
  iframe Hsize Hblock
  isplitr
  · ipureintro; exact Hk
  · iexists σ.flushed.length
    iapply monoListIdxOwn_get σ.flushed.length _ (by simp) $$ Hlb

end proof

end Perennial
