/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.lock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__lock
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.Cond__Broadcast
public import Perennial.Spec.sync.Cond__Wait
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Since
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.time.Timer__Stop
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__tryLock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId)
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.lock.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Broadcast : sync.Cond.Broadcast.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.Cond.Wait.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_Stop : time.Timer.Stop.spec (GF := GF) (hG := hG))
    (wp_tryLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.tryLock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.lock.spec (GF := GF) (hG := hG) := fun lt γ R _ blk k => by
  wp_start as ⟨#Hlt, Hk⟩
  unfold isLockTable
  icases Hlt with ⟨%mu, %cond, %m, %maxWait, %γm, Hlt⟩
  iNamed Hlt
  wp_auto
  ipersist lt
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HL⟩
  icases HL with ⟨%locks, HL⟩
  wp_apply wp_tryLock lt m γ R locks blk k $$ [$locks $HL $Hk] as %ok %locks' ⟨HL, Hk⟩
  cases ok with
  | true =>
    simp only [↓reduceIte]
    wp_auto
    wp_apply wp_Unlock $$ [$Hlock $Hown $HL]
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexact Hk
  | false =>
    -- wait for the locks of the other transactions
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply fupd_wp
    imod machineClockLb_min (L := hG.goose_localGS) with #Hclk
    imodintro
    wp_apply (wp_Now _) $$ [$Hclk] as %start -
    wp_apply wp_AfterFunc $$ [] as %timer #Htimer
    · -- the timer wakes the threads that wait
      wp_auto
      wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HL⟩
      wp_apply wp_Broadcast $$ [$Hcond]
      wp_apply wp_Unlock $$ [$Hlock $Hown $HL]
      ipureintro; trivial
    ihave #Hlocker := sync.Mutex_is_Locker γm mu
      iprop(∃ locks : GMap BlockId BlockLocks, ownLockTable m γ R locks) $$ [] Hlock
    · iPkgInit
    ihave HI : (∃ (ok : Bool),
        "HL" ∷ (∃ locks : GMap BlockId BlockLocks, ownLockTable m γ R locks) ∗
        "Hown" ∷ sync.ownMutex γm mu ∗ "ok" ∷ ok_ptr ↦ ok ∗
        "Hk" ∷ (if ok then afterLock γ R blk k else beforeLock γ R blk k) : IProp GF)
        $$ [HL Hown ok Hk]
    · iexists false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hown ok Hk
      iexists locks'
      iexact HL
    clear locks locks'
    wp_for HI
    cases ok with
    | true =>
      wp_auto
      simp only [false_neq_true, _root_.decide_false, _root_.decide_true,
        Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_Stop $$ [] as %active -
      · iright; iexact Htimer
      wp_apply wp_Unlock $$ [$Hlock $Hown $HL]
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iexact Hk
    | false =>
      wp_auto
      wp_apply (wp_Since _) $$ [$Hclk] as %elapsed -
      by_cases hlt : sint.Z elapsed < sint.Z maxWait
      · simp only [decide_eq_true hlt, _root_.decide_true, ↓reduceIte]
        wp_auto
        wp_apply wp_Wait cond _ iprop(sync.ownMutex γm mu ∗
            ∃ locks : GMap BlockId BlockLocks, ownLockTable m γ R locks)
          $$ [$Hcond $Hlocker $Hown $HL] as ⟨Hown, HL⟩
        icases HL with ⟨%locks, HL⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_apply wp_tryLock lt m γ R locks blk k $$ [$locks $HL $Hk] as %ok %locks' ⟨HL, Hk⟩
        wp_for_post
        iframe HΦ «$res0» blk xlock start timer
        iexists ok
        iframe Hown ok Hk
        iexists locks'
        iexact HL
      · simp only [decide_eq_false hlt, false_neq_true, _root_.decide_false, _root_.decide_true,
          Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply wp_Stop $$ [] as %active -
        · iright; iexact Htimer
        wp_apply wp_Unlock $$ [$Hlock $Hown $HL]
        iapply HΦ $$ %false
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hk

end proof

end Perennial
