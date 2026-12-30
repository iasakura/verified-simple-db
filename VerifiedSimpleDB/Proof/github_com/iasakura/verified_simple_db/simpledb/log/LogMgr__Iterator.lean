/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.Iterator`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Iterator
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__flush_
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator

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

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.spec (GF := GF) (hG := hG))
    (wp_newLogIterator : github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.spec (GF := GF) (hG := hG) := by
  intro lm γ dir logfile
  iintro %Φ ⟨#Hpkg, #Hlm⟩ HAU
  unfold isLogMgr
  iNamed Hlm
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%s, %Hwf, HR⟩
  wp_apply wp_flush $$ [$Hfields $HR] as ⟨HR, #Hdurable⟩
  · ipureintro; exact Hwf
  unfold isLogMgrFields
  iNamed Hfields
  unfold ownLogMgr
  iNamed HR
  -- the log holds the records `s.recs`
  iapply fupd_wp
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod HAU with ⟨%recs, Hlog, Hclose⟩
  unfold ownLog
  ihave %Heq := monoListAuthOwn_agree $$ Hrecs Hlog
  obtain rfl : s.recs = recs := Heq.2
  imod Hclose $$ Hlog with HΦ
  imodintro
  wp_auto
  wp_apply wp_newLogIterator fm dir $$ [$HisFm]
  -- the read of the last block, from the invariant: it holds the records of `logpage`
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := logN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold logDiskInv isDurable
  iNamedSuffix HI "_i"
  ihave %Heqf := monoListAuthOwn_agree $$ Hfull Hfull_i
  obtain ⟨-, rfl⟩ := Heqf
  ihave %Hpre := mono_list_auth_lb_valid $$ Hrecs Hrecs_i
  ihave %Hdur := mono_list_auth_lb_valid $$ Hdurable_i Hdurable
  obtain rfl := LogState.cur_eq Hpre.2 Hdur.2
  obtain ⟨Hblocks, Hcb⟩ := Hblocks_i
  have hn : uint.nat (W64 (s.full.length : Int)) = s.full.length := by have := Hwf.size; word
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _, _, cb
  isplitl [Hfile_i]
  · iframe Hfile_i
    ipureintro
    show (fb ++ [cb])[uint.nat (W64 (s.full.length : Int))]? = some cb
    rw [hn, ← Hblocks.1]; simp
  iintro Hfile_i
  imod Hmask
  imod HcloseI $$ [Hfile_i Hdurable_i Hfull_i]
  · iexists fb, cb, s.full, s.cur
    iframe Hfile_i Hdurable_i Hfull_i Hrecs_i
    ipureintro; exact ⟨Hblocks, Hcb⟩
  imodintro
  iintro %it ⟨Hit, -⟩
  wp_auto
  ihave #Hfull' := monoListLbOwn_get $$ Hfull
  wp_apply wp_Unlock $$ [$Hlock $Hown Hcurrentblk Hlatest Hsaved Hpage Hfull Hrecs]
  · inext
    iexists s
    isplitr
    · ipureintro; exact Hwf
    iexists saved, srs
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfull Hrecs Hlatest_lsn Hsaved_lsn Hsrs
    ipureintro; exact Hsrs
  iapply HΦ
  iframe Hdurable
  unfold isLogIterator logDiskInv
  iexists γ, dir, logfile, fm, _, _, cb, s.full, s.cur
  iframe Hit HisFm Hinv Hfull'
  ipureintro
  refine ⟨⟨rfl, ?_, ?_⟩, Hcb.length, Hcb.boundary_le, Hcb.records⟩
  · exact hn.symm
  · intro l hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
    have hlt : i < fb.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; have := Hblocks.1; omega
    exact (Hblocks.2 i _ l (List.getElem?_eq_getElem hlt) hi).2

end proof

end Perennial
