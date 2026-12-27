/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.Append`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Append
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.boundary
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__flush_
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__appendNewBlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetBytes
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

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_boundary : github_com.iasakura.verified_simple_db.simpledb.log.boundary.spec (GF := GF) (hG := hG))
    (wp_flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.spec (GF := GF) (hG := hG))
    (wp_appendNewBlock : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.appendNewBlock.spec (GF := GF) (hG := hG))
    (wp_SetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.spec (GF := GF) (hG := hG))
    (wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.spec (GF := GF) (hG := hG) := by
  intro lm γ dir logfile b r dq Hr
  iintro %Φ ⟨#Hpkg, #Hlm, Hb⟩ HAU
  unfold isLogMgr
  iNamed Hlm
  icases isLogMgrFields_open _ _ _ _ _ _ $$ Hfields with ⟨#Hfm, #Hlogfile, #Hlogpage, -, -⟩
  ihave %Hblen := ownSlice_len _ _ _ $$ Hb
  obtain ⟨hbl, hbl0⟩ := Hblen
  have hbs : uint.Z (W64 diskBlockSize) = 4096 := by decide
  have hbs' : diskBlockSize = 4096 := rfl
  have hneed : uint.Z (b.len + W64 8) = r.length + 8 := by word
  have hneed' : uint.Z (b.len + W64 8 + W64 8) = r.length + 16 := by word
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_BlockSize
  rw [hbs, hneed', decide_eq_false (by omega)]
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%s, %Hwf, HR⟩
  wp_apply wp_BlockSize
  icases ownLogMgr_page $$ HR with ⟨Hpage, HR⟩
  wp_apply wp_boundary lp s.pg (W64 diskBlockSize) (by rw [Hwf.page.length]; decide)
    $$ [$Hpage] as Hpage
  ihave HR := HR $$ Hpage
  have hbd : uint.Z (boundaryOf s.pg (W64 diskBlockSize)) = pageBoundary s.pg := by
    rw [← boundaryOf_nat]
  rw [hneed', hbd]
  -- the page has room for the record, in a new block if need be
  wp_join iprop(∃ (s' : LogState) (bv : w64),
    "HR" ∷ ownLogMgr lm γ dir logfile lp s' ∗
    "b" ∷ b_ptr ↦ bv ∗ "lm" ∷ lm_ptr ↦ lm ∗ "bytesneeded" ∷ bytesneeded_ptr ↦ (b.len + W64 8) ∗
    "%H" ∷ ⌜s'.Wf γ.start ∧ s'.recs = s.recs ∧ uint.nat bv = pageBoundary s'.pg ∧
      r.length + 16 ≤ uint.nat bv⌝) with [HR b lm bytesneeded] as H
  · have hcur : s.cur ≠ [] := by
      intro h
      have := Hwf.page
      rw [h] at this
      have := this.boundary_of_nil
      omega
    wp_apply wp_flush $$ [$Hfields $HR] as ⟨HR, -⟩
    · ipureintro; exact Hwf
    wp_apply wp_appendNewBlock $$ [$Hfields $HR] as %s' ⟨HR, %H'⟩
    · ipureintro; exact ⟨Hwf.flush, rfl, hcur⟩
    obtain ⟨Hwf', Hrecs', Hcur'⟩ := H'
    wp_apply wp_BlockSize
    isplitr
    · ipureintro; rfl
    iexists s', _
    iframe HR b lm bytesneeded
    ipureintro
    have hb := Hwf'.page
    rw [Hcur'] at hb
    have hb := hb.boundary_of_nil
    exact ⟨Hwf', Hrecs', by word, by word⟩
  · iexists s, _
    iframe HR b lm bytesneeded
    ipureintro
    exact ⟨Hwf, rfl, rfl, by rw [boundaryOf_nat]; omega⟩
  iNamed H
  obtain ⟨Hwf', Hrecs', Hbv, Hroom⟩ := H
  have hbvle := Hwf'.page.boundary_le
  have hpos : uint.nat (bv - (b.len + W64 8)) + 8 + r.length = pageBoundary s'.pg := by word
  have hnext : uint.nat (s'.latest + W64 1) = uint.nat s'.latest + 1 := by
    have := Hwf'.latest_lt; word
  unfold ownLogMgr
  iNamed HR
  wp_auto
  wp_apply wp_SetBytes lp s'.pg (bv - (b.len + W64 8)) b r dq
    (by rw [Hwf'.page.length]; word) $$ [$Hpage $Hb] as ⟨Hpage, Hb⟩
  wp_apply wp_SetInt lp _ (W64 0) (bv - (b.len + W64 8)) (by
    rw [file.updateBytes_length _ _ _ (by
      rw [List.length_append, file.encodeInt_length, Hwf'.page.length]; omega),
      Hwf'.page.length]; decide) $$ [$Hpage] as Hpage
  have hpage := Hwf'.page.append r _ hpos (by word)
  obtain ⟨pg', hpg'⟩ : ∃ pg', pg' = file.updateBytes (file.updateBytes s'.pg
      (uint.nat (bv - (b.len + W64 8))) (file.encodeInt (W64 r.length) ++ r)) 0
      (file.encodeInt (bv - (b.len + W64 8))) := ⟨_, rfl⟩
  rw [← hpg'] at hpage
  rw [← hpg']
  -- the log gets the record
  iapply fupd_wp
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod HAU with ⟨%recs, Hlog, Hclose⟩
  unfold ownLog
  ihave %Heq := monoListAuthOwn_agree $$ Hrecs Hlog
  obtain rfl : s'.recs = recs := Heq.2
  imod monoList_update_halves _ _ _ (s'.recs ++ [r]) (List.prefix_append ..) $$ Hrecs Hlog
    with ⟨Hrecs, Hlog⟩
  imod Hclose $$ Hlog with HΦ
  imodintro
  ihave #Hlb := monoListLbOwn_get $$ Hrecs
  have hrecs : (LogState.mk s'.fb s'.cb s'.full pg' (s'.cur ++ [r]) (s'.latest + W64 1)).recs =
      s'.recs ++ [r] := by simp [LogState.recs]
  have hlen : (s'.recs ++ [r]).length = γ.start + uint.nat (s'.latest + W64 1) := by
    rw [hnext, List.length_append, Hwf'.latest]
    simp only [List.length_cons, List.length_nil]; omega
  wp_apply wp_Unlock $$ [$Hlock $Hown Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs]
  · inext
    iexists LogState.mk s'.fb s'.cb s'.full pg' (s'.cur ++ [r]) (s'.latest + W64 1)
    isplitr
    · ipureintro
      exact ⟨Hwf'.full, hpage, Hwf'.size, by rw [hrecs]; exact hlen⟩
    rw [hrecs]
    iexists saved, srs
    iframe Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs Hsrs
    ipureintro; exact ⟨Hsrs.1.trans (List.prefix_append ..), Hsrs.2⟩
  iapply HΦ
  unfold isLSN
  iframe Hb Hlb
  ipureintro; exact hlen

end proof

end Perennial
