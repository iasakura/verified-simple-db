/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.appendNewBlock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__appendNewBlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Append
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetInt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.appendNewBlock.wp_proof
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.spec (GF := GF) (hG := hG))
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.appendNewBlock.spec (GF := GF) (hG := hG) := fun lm γ dir logfile fm lp s => by
  wp_start as ⟨#Hfields, Hlm, #Hdisk, %Hwf, %Hne⟩
  unfold ownLogMgr isDurable
  iNamed Hlm
  iNamed Hfields
  wp_auto
  wp_apply wp_Append $$ [$HisFm]
  -- the new block, with the log file from the invariant
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := logN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold logDiskInv
  iNamedSuffix HI "_i"
  ihave %Heqf := monoListAuthOwn_agree $$ Hfull Hfull_i
  obtain ⟨-, rfl⟩ := Heqf
  ihave %Hpre := mono_list_auth_lb_valid $$ Hrecs Hrecs_i
  ihave %Hdur := mono_list_auth_lb_valid $$ Hdurable_i Hdisk
  -- all the records are on disk, so the last block holds those of `logpage`
  obtain rfl := LogState.cur_eq Hpre.2 Hdur.2
  have hfull := Hblocks_i.1.append Hblocks_i.2 Hne
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hfile_i
  iintro %n ⟨%Hn, Hfile_i⟩
  imod Hmask
  have hrecs : (s.full ++ [s.cur]).flatten = s.recs := by simp [LogState.recs]
  imod monoList_update_halves _ _ _ (s.full ++ [s.cur]) (List.prefix_append ..) $$ Hfull Hfull_i
    with ⟨Hfull, Hfull_i⟩
  imod HcloseI $$ [Hfile_i Hdurable_i Hfull_i]
  · iexists fb ++ [cb], file.zeroBlock, s.full ++ [s.cur], []
    rw [List.append_nil, hrecs, show s.recs = s.full.flatten ++ s.cur from rfl]
    iframe Hfile_i Hdurable_i Hfull_i Hrecs_i
    ipureintro; exact ⟨hfull, .zero⟩
  imodintro
  iintro -
  wp_auto
  wp_apply wp_BlockSize
  wp_apply wp_SetInt lp s.pg (W64 0) (W64 diskBlockSize) (by rw [Hwf.page.length]; decide)
    $$ [$Hpage] as Hpage
  have hlen : (fb ++ [cb]).length = (s.full ++ [s.cur]).length := hfull.1
  have hn : n = W64 ((s.full ++ [s.cur]).length : Int) := by have := Hn.1; word
  subst hn
  obtain ⟨-, Hmax⟩ := Hn
  iapply HΦ $$ %(LogState.mk (s.full ++ [s.cur])
    (file.updateBytes s.pg 0 (file.encodeInt (W64 diskBlockSize))) [] s.latest)
  have hrecs' : (LogState.mk (s.full ++ [s.cur])
      (file.updateBytes s.pg 0 (file.encodeInt (W64 diskBlockSize))) [] s.latest).recs =
      s.recs := by rw [← hrecs]; simp [LogState.recs]
  isplitl
  · iexists saved, srs
    rw [hrecs']
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfull Hrecs Hlatest_lsn Hsaved_lsn Hsrs
    ipureintro; exact Hsrs
  · ipureintro
    refine ⟨⟨.reset Hwf.page.length, hlen ▸ hfull.count, ?_⟩, hrecs', rfl⟩
    unfold diskMaxBlocks at Hmax
    show (s.full ++ [s.cur]).length < 2 ^ 51
    omega

end proof

end Perennial
