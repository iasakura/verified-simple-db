/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.Pin`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Pin
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.Cond__Broadcast
public import Perennial.Spec.sync.Cond__Wait
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.time.Timer__Stop
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__tryToPin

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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Broadcast : sync.Cond.Broadcast.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.Cond.Wait.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_Stop : time.Timer.Stop.spec (GF := GF) (hG := hG))
    (wp_tryToPin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.tryToPin.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.spec (GF := GF) (hG := hG) := fun bm γ dir logfile blk => by
  wp_start as ⟨#Hbm, #Hisblk⟩
  unfold isBufferMgr
  icases Hbm with ⟨%mu, %cond, %bufs, %maxWait, %γm, %fm, Hbm⟩
  iNamed Hbm
  wp_auto
  ipersist bm
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  wp_apply wp_tryToPin _ _ _ _ _ _ blk Hwf $$ [$Hpool $HR $Hisblk] as %b %σ' ⟨HR, %Hwf', Hb⟩
  -- wait for a buffer
  wp_join iprop(∃ (b : Loc) (σ : BufferMgrState),
    "HR" ∷ ownBufferMgr bm γ dir logfile bufs σ ∗ "%Hwf" ∷ ⌜σ.Wf⌝ ∗
    "Hown" ∷ sync.ownMutex γm mu ∗ "b" ∷ b_ptr ↦ b ∗
    "Hb" ∷ (⌜b = null⌝ ∨ ⌜b ∈ bufs ∧ b ≠ null⌝ ∗
      ghostMapElem γ.pins b (.own pinFrac) (some blk))) with [HR Hown b Hb blk] as H
  · iapply fupd_wp
    imod machineClockLb_min (L := hG.goose_localGS) with #Hclk
    imodintro
    wp_apply (wp_Now _) $$ [$Hclk] as %start -
    wp_apply wp_AfterFunc $$ [] as %timer #Htimer
    · -- the timer wakes the threads that wait
      wp_auto
      wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
      wp_apply wp_Broadcast $$ [$Hcond]
      wp_apply wp_Unlock $$ [$Hlock $Hown $HR]
      ipureintro; trivial
    ihave #Hlocker := sync.Mutex_is_Locker γm mu
      iprop(∃ σ : BufferMgrState, ⌜σ.Wf⌝ ∗ ownBufferMgr bm γ dir logfile bufs σ) $$ [] Hlock
    · iPkgInit
    ihave HI : (∃ (b : Loc) (σ : BufferMgrState),
        "HR" ∷ ownBufferMgr bm γ dir logfile bufs σ ∗ "%Hwf" ∷ ⌜σ.Wf⌝ ∗
        "Hown" ∷ sync.ownMutex γm mu ∗ "b" ∷ b_ptr ↦ b ∗
        "Hb" ∷ (⌜b = null⌝ ∨ ⌜b ∈ bufs ∧ b ≠ null⌝ ∗
          ghostMapElem γ.pins b (.own pinFrac) (some blk)) : IProp GF) $$ [HR Hown b Hb]
    · iclear Hb
      iexists null, σ'
      iframe HR Hown b
      isplitr
      · ipureintro; exact Hwf'
      · ileft; ipureintro; rfl
    clear Hwf Hwf' σ σ'
    wp_for HI
    by_cases hb : b = null
    · rw [decide_eq_true hb]
      wp_auto
      wp_apply (wp_Since _) $$ [$Hclk] as %elapsed -
      by_cases hlt : sint.Z elapsed < sint.Z maxWait
      · simp only [decide_eq_true hlt, _root_.decide_true, ↓reduceIte]
        wp_auto
        wp_apply wp_Wait cond _ iprop(sync.ownMutex γm mu ∗
            ∃ σ : BufferMgrState, ⌜σ.Wf⌝ ∗ ownBufferMgr bm γ dir logfile bufs σ)
          $$ [$Hcond $Hlocker Hown HR] as ⟨Hown, HR⟩
        · iframe Hown
          iexists σ
          iframe HR
          ipureintro; exact Hwf
        clear Hwf σ
        icases HR with ⟨%σ, %Hwf, HR⟩
        wp_apply wp_tryToPin _ _ _ _ _ _ blk Hwf $$ [$Hpool $HR $Hisblk]
          as %b2 %σ2 ⟨HR, %Hwf2, Hb⟩
        wp_for_post
        iframe blk start timer
        iexists b2, σ2
        iframe HR Hown b Hb
        ipureintro; exact Hwf2
      · simp only [decide_eq_false hlt, false_neq_true, _root_.decide_false, _root_.decide_true,
          Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply wp_Stop $$ [] as %active -
        · iright; iexact Htimer
        isplitr
        · ipureintro; rfl
        iexists b, σ
        iframe HR Hown b Hb
        ipureintro; exact Hwf
    · rw [decide_eq_false hb]
      wp_pures
      simp only [false_neq_true, _root_.decide_false, _root_.decide_true, Bool.false_eq_true,
        ↓reduceIte]
      wp_auto
      wp_apply wp_Stop $$ [] as %active -
      · iright; iexact Htimer
      isplitr
      · ipureintro; rfl
      iexists b, σ
      iframe HR Hown b Hb
      ipureintro; exact Hwf
  · iexists b, σ'
    iframe HR Hown b Hb
    ipureintro; exact Hwf'
  clear Hwf Hwf'
  icases H with ⟨%b1, %σ1, H⟩
  iNamed H
  wp_apply wp_Unlock $$ [$Hlock $Hown HR]
  · inext
    iexists σ1
    iframe HR
    ipureintro; exact Hwf
  iapply HΦ
  icases Hb with (%hb | ⟨%hb, Hpin⟩)
  · subst hb
    simp only [_root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    itrivial
  · simp only [decide_eq_false hb.2, Bool.not_false, ↓reduceIte]
    unfold ownPin isBufferLock
    iexists bm, dir, logfile, mu, bufs, γm
    iframe Hpin Hlock
    iapply BigSepL.bigSepL_mem hb.1 $$ Hmus

end proof

end Perennial
