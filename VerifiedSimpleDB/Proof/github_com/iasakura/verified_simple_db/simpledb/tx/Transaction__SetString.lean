/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.SetString`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__SetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__XLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__getBuffer
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__SetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionSteps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery
open github_com.iasakura.verified_simple_db.simpledb.tx

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetString.wp_proof
    (wp_XLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.spec (GF := GF) (hG := hG))
    (wp_getBuffer : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.getBuffer.spec (GF := GF) (hG := hG))
    (wp_SetString : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetString.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetString.spec (GF := GF) (hG := hG) := fun tx γ t v blk off str hpin hoff hname => by
  wp_start as ⟨Htx, #Hblk⟩
  unfold ownTransaction
  icases Htx with ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, Htx⟩
  iNamedSuffix Htx "_t"
  ihave #Hblk' := Hblk
  unfold isDatabaseBlock
  icases Hblk' with ⟨#Hl, #HisBlock, %hne⟩
  iapply fupd_wp
  imod isLockable_isBlockLock $$ Hlockable_t Hl with #Hlock
  imodintro
  wp_auto
  wp_apply wp_XLock cm γ.locks (lockResource γ) locks blk $$ [$Hcm_t $Hlock] as %ok Hok
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases ownLocked_noXLock $$ Hlocked_t Hok with ⟨%locks', Hcm_t, Hlocked_t⟩
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks', old
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hcm_t Hlocked_t Hbl_t
  | true =>
    simp only [↓reduceIte]
    icases Hok with ⟨Hcm_t, HR⟩
    ihave Hlocked_t := ownLocked_xlock $$ Hlocked_t HR
    wp_auto
    wp_apply wp_getBuffer bl γ.recovery.buffer v.pins blk hpin $$ [$Hbl_t] as %b ⟨Hb, Hbl_t⟩
    have hk : (locks.insert blk .xlock) !! blk = some .xlock := GMap.lookup_insert _ _ _
    icases ownLocked_write hk hne $$ Hlocked_t with ⟨%c, %w, %hc, Hc, Hlocked_t⟩
    wp_apply wp_SetString rm γ.recovery t old b blk off str w c hc.1 hoff hname
      $$ [$Hrm_t $Htx_t $Hb $Hc] as ⟨Htx_t, Hb, Hc⟩
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iexists c
    isplitr
    · ipureintro; exact hc.2
    ihave Hlocked_t := Hlocked_t $$ %_ %(by rw [updateBytes_length _ _ _ (by rw [hc.2.length]; rw [List.length_append, encodeInt_length]; omega)]; exact hc.2.length) Hc
    ihave Hbl_t := Hbl_t $$ Hb
    rw [show (v.write blk c _).pins = v.pins from rfl]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks.insert blk .xlock, old ∪ {[blk := c]}
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hcm_t Hlocked_t Hbl_t

end proof

end Perennial
