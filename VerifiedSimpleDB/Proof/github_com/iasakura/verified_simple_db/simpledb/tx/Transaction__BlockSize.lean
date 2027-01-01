/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.BlockSize`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.BlockSize.wp_proof
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.BlockSize.spec (GF := GF) (hG := hG) := fun tx γ t v => by
  wp_start as Htx
  unfold ownTransaction
  icases Htx with ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, Htx⟩
  iNamedSuffix Htx "_t"
  wp_auto
  wp_apply wp_BlockSize
  iapply HΦ
  iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks, old
  iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
  iframe Htx_t Hcm_t Hlocked_t Hbl_t

end proof

end Perennial
