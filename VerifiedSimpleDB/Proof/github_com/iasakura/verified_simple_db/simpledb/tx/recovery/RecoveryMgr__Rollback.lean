/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.Rollback`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__Rollback
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__undoUpdates
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__FlushAll
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Flush
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryEnd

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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Rollback.wp_proof
    (wp_undoUpdates : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.undoUpdates.spec (GF := GF) (hG := hG))
    (wp_FlushAll : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.spec (GF := GF) (hG := hG))
    (wp_appendTxRecord : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord.spec (GF := GF) (hG := hG))
    (wp_Flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Rollback.spec (GF := GF) (hG := hG) := by
  intro rm γ t old cs hcs
  wp_start as ⟨#Hrm, Htx, Hc⟩
  wp_auto
  wp_apply wp_undoUpdates rm γ t old cs hcs $$ [$Hrm $Htx $Hc] as ⟨Htx, Hc⟩
  unfold isRecoveryMgr isRecovery
  iNamed Hrm
  iNamed Hrec
  unfold ownTx
  icases Htx with ⟨%us, Ht⟩
  icases ownContents_versions $$ Hc with ⟨%hs, %hhs, Hv, Hw⟩
  have hdom : ∀ blk, (hs !! blk).isSome = (old !! blk).isSome := hhs.1
  iapply fupd_wp
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  ihave %hch := recoveryInv_changed hdom $$ HI Ht Hv Hw
  imod HcloseI $$ HI
  imodintro
  wp_auto
  wp_apply wp_FlushAll bm γ.buffer dir logfile t (Qp.half 1) (Std.toList (M := GMap BlockId) hs)
    (fun m hm => hch m.1 m.2 (Std.toList_get.mp hm)) $$ [$HisBm Hv] as Hv
  · iapply ownVersions_toList.1 $$ Hv
  icases flushed_toList $$ Hv with ⟨Hv, #Hflushed⟩
  have h := wp_appendTxRecord lm γ.buffer.log dir logfile t (.rollback t) (.inr (.inr rfl))
  simp only [LogRecord.op] at h
  wp_apply h $$ [$HisLm]
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  icases recoveryInv_finish (r := .rollback t) (.inr ⟨rfl, rfl, rfl⟩) hhs (fun _ => rfl) $$ HI Ht Hv Hflushed Hw
    with ⟨%start, %recs, Hlog, #Hstart, HI⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hlog
  iintro Hlog
  imod Hmask
  imod HI $$ Hlog with ⟨HI, Ht, Hv, Hw⟩
  imod HcloseI $$ HI
  imodintro
  iintro %lsn #Hlsn
  wp_auto
  wp_apply wp_Flush lm γ.buffer.log dir logfile lsn _ $$ [$HisLm $Hlsn] as -
  iapply HΦ
  iapply versions_ownContents hhs $$ Hv Hw

end proof

end Perennial
