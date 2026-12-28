/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.flush`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__flush_
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Write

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

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.wp_proof
    (wp_Write : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.spec (GF := GF) (hG := hG) := fun lm γ dir logfile fm lp s => by
  wp_start as ⟨#Hfields, Hlm, %Hwf⟩
  unfold ownLogMgr
  iNamed Hlm
  iNamed Hfields
  have hn : uint.nat (W64 (s.full.length : Int)) = s.full.length := by have := Hwf.size; word
  wp_auto
  wp_apply wp_Write $$ [$HisFm $Hpage]
  · ipureintro; exact Hwf.page.length
  -- the write, with the log file from the invariant
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := logN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold logDiskInv
  iNamedSuffix HI "_i"
  ihave %Heqf := monoListAuthOwn_agree $$ Hfull Hfull_i
  obtain ⟨-, rfl⟩ := Heqf
  ihave %Hpre := mono_list_auth_lb_valid $$ Hrecs Hrecs_i
  have hfb := Hblocks_i.1.1
  rw [← hfb] at hn
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hfile_i
  isplitr
  · ipureintro; simp only [← hfb, hn, List.length_append]; omega
  simp only [← hfb, hn, writeBlock_last]
  iintro Hfile_i
  imod Hmask
  ihave #Hlb := monoListLbOwn_get $$ Hrecs
  imod monoListAuthOwn_update s.recs Hpre.2 $$ Hdurable_i with ⟨Hdurable_i, #Hdlb⟩
  imod HcloseI $$ [Hfile_i Hdurable_i Hfull_i]
  · iexists fb, s.pg, s.full, s.cur
    rw [show s.full.flatten ++ s.cur = s.recs from rfl]
    iframe Hfile_i Hdurable_i Hfull_i Hlb
    ipureintro; exact ⟨Hblocks_i.1, Hwf.page⟩
  imodintro
  iintro Hpage
  wp_auto
  iapply HΦ
  unfold isDurable
  isplitl
  · iexists s.latest, s.recs
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfull Hrecs Hlatest_lsn Hdlb
    ipureintro; exact List.prefix_rfl
  · iexact Hdlb

end proof

end Perennial
