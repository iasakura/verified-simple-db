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
  wp_start as ⟨#Hfields, Hlm, %Hwf, %Hcb, %Hne⟩
  unfold ownLogMgr
  iNamed Hlm
  iNamed Hfields
  wp_auto
  wp_apply wp_Append $$ [$HisFm]
  -- the new block, with the log file from the mutex and from the invariant
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := logN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold logDiskInv
  iNamedSuffix HI "_i"
  ihave %Heq := diskPointsto_agree $$ Hfile Hfile_i
  obtain ⟨rfl, -⟩ := List.append_inj' Heq rfl
  ihave %Heqf := monoListAuthOwn_agree $$ Hfull Hfull_i
  obtain ⟨-, rfl⟩ := Heqf
  ihave %Hpre := mono_list_auth_lb_valid $$ Hrecs Hrecs_i
  rw [← Heq]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  isplitl [Hfile Hfile_i]
  · iapply (diskPointsto_half _ _ _ _).2; iframe
  iintro %n ⟨%Hn, Hf⟩
  icases (diskPointsto_half _ _ _ _).1 $$ Hf with ⟨Hfile, Hfile_i⟩
  imod Hmask
  have hrecs : (s.full ++ [s.cur]).flatten = s.recs := by simp [LogState.recs]
  have hfull := Hwf.full.append Hwf.page Hne
  ihave #Hlb := monoListLbOwn_get $$ Hrecs
  imod monoListAuthOwn_update s.recs Hpre.2 $$ Hdurable_i with ⟨Hdurable_i, -⟩
  imod monoList_update_halves _ _ _ (s.full ++ [s.cur]) (List.prefix_append ..) $$ Hfull Hfull_i
    with ⟨Hfull, Hfull_i⟩
  imod HcloseI $$ [Hfile_i Hdurable_i Hfull_i]
  · iexists s.fb ++ [s.cb], file.zeroBlock, s.full ++ [s.cur], []
    rw [List.append_nil, hrecs]
    iframe Hfile_i Hdurable_i Hfull_i Hlb
    ipureintro; exact ⟨Hcb ▸ hfull, .zero⟩
  imodintro
  iintro -
  wp_auto
  wp_apply wp_BlockSize
  wp_apply wp_SetInt lp s.pg (W64 0) (W64 diskBlockSize) (by rw [Hwf.page.length]; decide)
    $$ [$Hpage] as Hpage
  have hn : n = W64 ((s.fb ++ [s.cb]).length : Int) := by have := Hn.1; word
  subst hn
  obtain ⟨-, Hmax⟩ := Hn
  iapply HΦ $$ %(LogState.mk (s.fb ++ [s.cb]) file.zeroBlock (s.full ++ [s.cur])
    (file.updateBytes s.pg 0 (file.encodeInt (W64 diskBlockSize))) [] s.latest)
  have hrecs' : (LogState.mk (s.fb ++ [s.cb]) file.zeroBlock (s.full ++ [s.cur])
      (file.updateBytes s.pg 0 (file.encodeInt (W64 diskBlockSize))) [] s.latest).recs =
      s.recs := by rw [← hrecs]; simp [LogState.recs]
  isplitl
  · iexists saved, srs
    rw [hrecs']
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs Hsrs
    ipureintro; exact Hsrs
  · ipureintro
    refine ⟨⟨Hcb ▸ hfull, .reset Hwf.page.length, ?_, ?_⟩, hrecs', rfl⟩
    · unfold diskMaxBlocks at Hmax
      simp only [List.length_append] at Hmax ⊢; omega
    · rw [hrecs']; exact Hwf.latest

end proof

end Perennial
