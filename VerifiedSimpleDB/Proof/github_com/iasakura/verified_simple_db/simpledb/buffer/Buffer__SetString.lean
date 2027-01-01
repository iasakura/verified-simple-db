/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.SetString`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__SetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__setModified
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetString.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_SetString : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.spec (GF := GF) (hG := hG))
    (wp_setModified : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.setModified.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetString.spec (GF := GF) (hG := hG) := by
  intro b γ blk off t lsn str rs Hoff ht
  iintro %Φ ⟨#Hpkg, Hpin, #Hrs⟩ HAU
  unfold ownPin
  iNamed Hpin
  wp_method_call
  wp_call
  wp_auto
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  ihave %Hb := ownBufferMgr_pin $$ HR Hpin
  obtain ⟨i, s, hi, rfl, hblk, -⟩ := Hb
  obtain ⟨h, hh, Hs⟩ := Hwf.holds _ _ _ hi hblk
  obtain ⟨vs, v, rfl, hpage, -⟩ := Hs.page
  icases ownBufferMgr_open hi $$ HR with ⟨-, Hb, Havail, Hblocks, Hflushed, Hpinned, HR⟩
  icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk,
    Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩
  icases isBuffer_open _ _ _ _ _ $$ Hfields with ⟨%fm, %lm, #fm, #lm, #contents, -, -, #Hinv⟩

  wp_auto
  wp_apply wp_SetString p s.page off str (by rw [Hwf.page_length _ _ hi]; word) $$ [$Hpage]
    as Hpage
  wp_apply wp_setModified $$ [$Htxnum $Hlsn] as ⟨Htxnum, Hlsn⟩
  rw [hpage]
  obtain ⟨pg, hpg⟩ : ∃ pg, pg = updateBytes v.contents (uint.nat off) (encodeInt (W64 str.length) ++ str) := ⟨_, rfl⟩
  rw [← hpg]
  have hlen : pg.length = diskBlockSize := by
    have := Hwf.page_length _ _ hi
    rw [hpage] at this
    rw [hpg, file.updateBytes_length _ _ _ (by simp [file.encodeInt_length, this]; omega), this]
  ihave ⟨#Hlog', %Hle⟩ := isLSN_modify pg t (Hwf.lsn _ _ hi) $$ Hlog Hrs
  -- the block gets a new version
  iapply fupd_wp
  imod inv_acc_timeless (E := ⊤) (N := bufN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  imod HAU with ⟨%vs', %v', Hblock, HcloseAU⟩
  ihave %Hlk := ghost_map_lookup $$ Hblocks [Hblock]
  · unfold ownBlock; iexact Hblock
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp (Option.some.inj (hh.symm.trans Hlk))
  imod bufferDiskInv_change ⟨pg, t, rs⟩ $$ HI Hblocks Hblock with ⟨HI, Hblocks, Hblock⟩
  rw [← hpg]
  imod HcloseAU $$ Hblock with HΦ
  imod HcloseI $$ HI
  imodintro
  have Hwf' := Hwf.modify hi hblk hh hlen ht Hle
  ihave HR := HR $$ %(σ.modify i s blk (vs ++ [v]) pg t lsn rs) %(s.modify pg t lsn rs) %_ %_ %_ []
    [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail Hblocks Hflushed Hpinned
  · ipureintro
    refine ⟨rfl, rfl, ?_, rfl, rfl⟩
    have := available_set (s := s) (s.modify pg t lsn rs) hi
    exact congrArg (fun n : Nat => W64 n) (Nat.add_right_cancel this)
  · iapply (ownBuffer_open _ _ _ _).2
    simp only [BufferState.modify]
    iexists p, blk1
    iframe Hfields Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
    isplitr
    · ipureintro; exact Hblkeq
    · iright; iexact Hlog'
  wp_apply wp_Unlock $$ [$Hlock $Hown HR]
  · inext
    iexists _
    iframe HR
    ipureintro; exact Hwf'
  iapply HΦ
  iexists bm, dir, logfile, mu, bufs, γm
  iframe Hpin
  iframe #

end proof

end Perennial
