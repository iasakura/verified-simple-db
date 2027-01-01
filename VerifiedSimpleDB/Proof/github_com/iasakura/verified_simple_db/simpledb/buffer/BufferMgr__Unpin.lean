/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.Unpin`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Unpin
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.Cond__Broadcast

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

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Broadcast : sync.Cond.Broadcast.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.spec (GF := GF) (hG := hG) := fun bm γ dir logfile b blk => by
  wp_start as ⟨#Hbm, Hpin⟩
  unfold isBufferMgr
  icases Hbm with ⟨%mu, %cond, %bufs, %maxWait, %γm, %fm, Hbm⟩
  iNamed Hbm
  unfold ownPin
  icases Hpin with ⟨%_, %_, %_, %_, %_, %_, -, -, Hpin⟩
  wp_auto
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  ihave %Hb := ownBufferMgr_pin $$ HR Hpin
  obtain ⟨i, s, hi, rfl, hblk, hpos⟩ := Hb
  icases ownBufferMgr_open hi $$ HR with ⟨-, Hb, Havail, Hblocks, Hflushed, Hpinned, HR⟩
  icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk,
    Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩
  icases isBuffer_open _ _ _ _ _ $$ Hfields with ⟨%fm, %lm, #fm, #lm, #contents, #HisFm, #HisLm,
    #Hinv⟩

  have hlt := Hwf.pins _ _ hi
  have havail := available_set (s := s) { s with pins := s.pins - 1 } hi
  have hle : σ.available ≤ σ.bufs.length := List.countP_le_length
  have Hwf' := Hwf.setPins (s.pins - 1) hi hblk (by omega)
  rw [hblk]
  ihave Hunpinned : ghostMapElem γ.pins s.ptr (.own (unpinnedFrac (s.pins - 1))) (some blk)
      $$ [Hunpinned Hpin]
  · have h := unpinnedFrac_succ (n := s.pins - 1) (by omega)
    rw [show s.pins - 1 + 1 = s.pins by omega] at h
    rw [h]
    iapply (ghostMapElem_fractional s.ptr γ.pins (some blk)).fractional _ _ |>.2
    iframe Hunpinned Hpin
  wp_auto
  -- the last pin makes the buffer available
  wp_join iprop(∃ n : w64,
    "Havail" ∷ bm.[BufferMgr, go!"numAvailable"] ↦ n ∗ "bm" ∷ bm_ptr ↦ bm ∗
    "%Hn" ∷ ⌜W64 ((σ.setBuffer i { s with pins := s.pins - 1 }).available : Int) = n⌝)
    with [Havail bm] as H
  · wp_apply wp_Broadcast $$ [$Hcond]
    isplitr
    · ipureintro; rfl
    iexists _
    iframe Havail bm
    ipureintro
    have h1 : s.pins - 1 = 0 := by word
    have h2 : ¬ s.pins = 0 := by omega
    rw [ite_eq_right h2, ite_eq_left h1] at havail
    have h3 : (σ.setBuffer i { s with pins := s.pins - 1 }).available = σ.available + 1 := havail
    rw [h3]
    word
  · iexists _
    iframe Havail bm
    ipureintro
    have h1 : ¬ s.pins - 1 = 0 := by word
    have h2 : ¬ s.pins = 0 := by omega
    rw [ite_eq_right h2, ite_eq_right h1] at havail
    exact congrArg (fun n : Nat => W64 n) havail
  iNamed H
  ihave HR := HR $$ %(σ.setBuffer i { s with pins := s.pins - 1 })
    %{ s with pins := s.pins - 1 } %_ %_ %_ []
    [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail Hblocks Hflushed Hpinned
  · ipureintro; exact ⟨rfl, rfl, Hn, rfl, rfl⟩
  · iapply (ownBuffer_open _ _ _ _).2
    rw [show W64 (s.pins : Int) - W64 1 = W64 ((s.pins - 1 : Nat) : Int) by word]
    simp only [hblk]
    iexists p, blk1
    iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
    ipureintro; rw [← hblk]; exact Hblkeq
  wp_auto
  wp_apply wp_Unlock $$ [$Hlock $Hown HR]
  · inext
    iexists _
    iframe HR
    ipureintro; exact Hwf'
  iapply HΦ
  itrivial

end proof

end Perennial
