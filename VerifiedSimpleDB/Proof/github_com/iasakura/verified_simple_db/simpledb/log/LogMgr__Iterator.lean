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
  wp_auto
  wp_apply wp_newLogIterator fm dir $$ [$HisFm]
  -- the read of the last block: the log holds the records `s.recs`
  imod HAU with ⟨%recs, Hlog, Hclose⟩
  unfold ownLog
  ihave %Heq := monoListAuthOwn_agree $$ Hrecs Hlog
  obtain rfl : s.recs = recs := Heq.2
  imodintro
  iexists _, _, s.pg
  isplitl [Hfile]
  · iframe Hfile
    ipureintro
    have hn : uint.nat (W64 (s.fb.length : Int)) = s.fb.length := by have := Hwf.size; word
    show (s.fb ++ [s.pg])[uint.nat (W64 (s.fb.length : Int))]? = some s.pg
    rw [hn]; simp
  iintro Hfile
  imod Hclose $$ Hlog with HΦ
  imodintro
  iintro %it ⟨Hit, -⟩
  wp_auto
  ihave #Hfull' := monoListLbOwn_get $$ Hfull
  wp_apply wp_Unlock $$ [$Hlock $Hown Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs]
  · inext
    iexists { s with cb := s.pg }
    isplitr
    · ipureintro; exact Hwf.flush
    iexists saved, srs
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs Hlatest_lsn Hsaved_lsn Hsrs
    ipureintro; exact Hsrs
  iapply HΦ
  iframe Hdurable
  unfold isLogIterator
  iexists γ, dir, logfile, fm, _, _, s.pg, s.full, s.cur
  iframe Hit HisFm Hinv Hfull'
  ipureintro
  refine ⟨⟨rfl, ?_, ?_⟩, Hwf.page.length, Hwf.page.boundary_le, Hwf.page.records⟩
  · have := Hwf.size; have := Hwf.full.1; word
  · intro l hl
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
    have hlt : i < s.fb.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; have := Hwf.full.1; omega
    exact (Hwf.full.2 i _ l (List.getElem?_eq_getElem hlt) hi).2

end proof

end Perennial
