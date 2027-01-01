/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.TransactionMgr.NewTransaction`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr__NewTransaction
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr__nextTxnum
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.NewTransaction.wp_proof
    (wp_nextTxnum : github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.nextTxnum.spec (GF := GF) (hG := hG))
    (wp_NewRecoveryMgr : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr.spec (GF := GF) (hG := hG))
    (wp_NewConcurrencyMgr : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr.spec (GF := GF) (hG := hG))
    (wp_newBufferList : github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.NewTransaction.spec (GF := GF) (hG := hG) := fun tm γ => by
  wp_start as #Htm
  ihave #Htm' := Htm
  unfold isTransactionMgr
  icases Htm' with ⟨%fm, %lm, %bm, %lt, %mu, %dir, %logfile, %γm, Htm'⟩
  iNamedSuffix Htm' "_m"
  iapply wp_fupd
  wp_auto
  wp_apply wp_nextTxnum tm γ $$ [] as %t ⟨%ht, Hunused⟩
  · unfold isTransactionMgr; iexact Htm
  wp_apply wp_NewRecoveryMgr t lm bm γ.recovery dir logfile ht $$ [$Hrec_m $Hunused] as %rm ⟨#Hrm, Htx⟩
  wp_apply wp_NewConcurrencyMgr lt γ.locks (lockResource γ) $$ [$Hlt_m] as %cm Hcm
  ihave #HisBm := isRecovery_isBufferMgr $$ Hrec_m
  wp_apply wp_newBufferList bm γ.recovery.buffer dir logfile $$ [$HisBm] as %bl Hbl
  iStructNamed «$r0»
  ipersist fm
  ipersist bm
  ipersist recoveryMgr
  ipersist concurMgr
  ipersist buffers
  imodintro
  iapply HΦ $$ %_ %t
  unfold ownTransaction
  ihave Hlocked := ownLocked_empty (γ := γ) (t := t)
  iexists fm, bm, rm, cm, bl, dir, logfile, lm, ∅, ∅
  rw [show TxView.empty.pins = ∅ from rfl]
  iframe fm bm recoveryMgr concurMgr buffers HisFm_m Hrec_m Hrm Hlockable_m
  iframe Htx Hcm Hlocked Hbl

end proof

end Perennial
