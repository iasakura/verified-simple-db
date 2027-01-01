/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.NewRecoveryMgr`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverySteps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr.wp_proof
    (wp_appendTxRecord : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr.spec (GF := GF) (hG := hG) := by
  intro t lm bm γ dir logfile ht0
  wp_start as ⟨#Hrec, Hunused⟩
  ihave #Hrec' := Hrec
  unfold isRecovery
  iNamed Hrec'
  iapply wp_fupd
  wp_auto
  have h := wp_appendTxRecord lm γ.buffer.log dir logfile t (.start t) (.inl rfl)
  simp only [LogRecord.op] at h
  wp_apply h $$ [$HisLm]
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  icases recoveryInv_begin $$ HI Hunused with ⟨%recs, Hlog, HI⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hlog
  iintro Hlog
  imod Hmask
  imod HI $$ Hlog with ⟨HI, Htx⟩
  imod HcloseI $$ HI
  imodintro
  iintro %lsn -
  wp_auto
  iStructNamed «$r0»
  ipersist lm
  ipersist bm
  ipersist txnum
  imodintro
  iapply HΦ
  unfold isRecoveryMgr isRecovery
  iframe Htx
  iexists lm, bm, dir, logfile
  iframe lm bm txnum
  isplitr
  · ipureintro; exact ht0
  · iexists rs
    iframe HisLm HisBm Hinv Hzero

end proof

end Perennial
