/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.Size`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Size
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__SLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Length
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Size.wp_proof
    (wp_endOfFile : github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile.spec (GF := GF) (hG := hG))
    (wp_SLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.spec (GF := GF) (hG := hG))
    (wp_Length : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Size.spec (GF := GF) (hG := hG) := fun tx γ t v f => by
  wp_start as ⟨Htx, #Hf⟩
  unfold ownTransaction
  icases Htx with ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, Htx⟩
  iNamedSuffix Htx "_t"
  ihave #Hl : isLockable γ (endBlock f) $$ []
  · unfold isDatabaseFile; iexact Hf
  iapply fupd_wp
  imod isLockable_isBlockLock $$ Hlockable_t Hl with #Hlock
  imodintro
  wp_auto
  wp_apply wp_endOfFile
  wp_apply wp_SLock cm γ.locks (lockResource γ) locks (endBlock f) $$ [$Hcm_t $Hlock] as %ok Hok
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
    icases ownLocked_size hk $$ Hlocked_t with ⟨%n, %hn, Hn, Hlocked_t⟩
    wp_auto
    wp_apply wp_Length fm dir f $$ [$HisFm_t]
    rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
    unfold ownSizePart
    icases Hn with ⟨Hn, Hdb, #Hblks⟩
    ihave #HisBm := isRecovery_isBufferMgr $$ Hrec_t
    imod ownSize_file $$ HisBm Hn with ⟨%bs, %hbs, Hfile, Hclose⟩
    imodintro
    iexists _, bs
    iframe Hfile
    iintro %m ⟨%hm, Hfile⟩
    imod Hclose $$ Hfile with Hn
    imodintro
    iintro -
    wp_auto
    obtain rfl : n = uint.nat m := by rw [← hbs, hm.1]
    iapply HΦ $$ %_ %true
    simp only [↓reduceIte]
    isplitr
    · ipureintro; exact hn
    ihave Hlocked_t := Hlocked_t $$ %_ [$Hn $Hdb $Hblks]
    rw [show (v.size f _).pins = v.pins from rfl]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks', old
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hcm_t Hlocked_t Hbl_t

end proof

end Perennial
