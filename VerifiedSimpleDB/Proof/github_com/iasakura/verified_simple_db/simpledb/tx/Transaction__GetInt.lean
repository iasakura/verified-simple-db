/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.GetInt`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__GetInt
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__SLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__getBuffer
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__GetInt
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetInt.wp_proof
    (wp_SLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.spec (GF := GF) (hG := hG))
    (wp_getBuffer : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.getBuffer.spec (GF := GF) (hG := hG))
    (wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetInt.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetInt.spec (GF := GF) (hG := hG) := fun tx γ t v blk off hpin hoff => by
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
  wp_apply wp_SLock cm γ.locks (lockResource γ) locks blk $$ [$Hcm_t $Hlock] as %ok Hok
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ $$ %_ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks, old
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hok Hlocked_t Hbl_t
  | true =>
    simp only [↓reduceIte]
    icases ownLocked_afterSLock $$ Hlocked_t Hok with ⟨%locks', %k, %hk, Hcm_t, Hlocked_t⟩
    wp_auto
    wp_apply wp_getBuffer bl γ.recovery.buffer v.pins blk hpin $$ [$Hbl_t] as %b ⟨Hb, Hbl_t⟩
    icases ownLocked_read hk hne $$ Hlocked_t with ⟨%c, %q, %w, %hc, Hc, Hlocked_t⟩
    unfold ownContents
    icases Hc with ⟨%vs, %bv, Hc, %hv, Hw⟩
    wp_apply wp_GetInt b γ.recovery.buffer blk off hoff $$ [$Hb]
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _, vs, bv
    iframe Hc
    iintro Hc
    imod Hmask
    imodintro
    iintro Hb
    wp_auto
    rw [hv]
    iapply HΦ $$ %_ %true
    simp only [↓reduceIte]
    iexists c
    isplitr
    · ipureintro; exact hc
    isplitr
    · ipureintro; rfl
    ihave Hlocked_t := Hlocked_t $$ [Hc Hw]
    · iexists vs, bv
      iframe Hc Hw
      ipureintro; exact hv
    ihave Hbl_t := Hbl_t $$ Hb
    rw [show (v.read blk c).pins = v.pins from rfl]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks', old
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hcm_t Hlocked_t Hbl_t

end proof

end Perennial
