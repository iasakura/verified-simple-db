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
  have hn : uint.nat (W64 (s.fb.length : Int)) = s.fb.length := by have := Hwf.size; word
  wp_auto
  wp_apply wp_Write $$ [$HisFm $Hpage]
  · ipureintro; exact Hwf.page.length
  -- the write, with the log file from the mutex and from the invariant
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
  · isplitl
    · iapply (diskPointsto_half _ _ _ _).2; iframe
    · ipureintro; simp only [hn, List.length_append]; omega
  simp only [hn, writeBlock_last]
  iintro Hf
  icases (diskPointsto_half _ _ _ _).1 $$ Hf with ⟨Hfile, Hfile_i⟩
  imod Hmask
  ihave #Hlb := monoListLbOwn_get $$ Hrecs
  imod monoListAuthOwn_update s.recs Hpre.2 $$ Hdurable_i with ⟨Hdurable_i, #Hdlb⟩
  imod HcloseI $$ [Hfile_i Hdurable_i Hfull_i]
  · iexists s.fb, s.pg, s.full, s.cur
    rw [show s.full.flatten ++ s.cur = s.recs from rfl]
    iframe Hfile_i Hdurable_i Hfull_i Hlb
    ipureintro; exact ⟨Hwf.full, Hwf.page⟩
  imodintro
  iintro Hpage
  wp_auto
  iapply HΦ
  unfold isDurable
  isplitl
  · rw [show ({ s with cb := s.pg } : LogState).recs = s.recs from rfl]
    iexists s.latest, s.recs
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs Hdlb
    ipureintro
    exact ⟨List.prefix_rfl, Hwf.latest⟩
  · iexact Hdlb

end proof

end Perennial
