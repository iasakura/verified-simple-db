/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.Rollback`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Rollback
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__Rollback
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__Release
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__unpinAll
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Rollback.wp_proof
    (wp_Rollback : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Rollback.spec (GF := GF) (hG := hG))
    (wp_Release : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.Release.spec (GF := GF) (hG := hG))
    (wp_unpinAll : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpinAll.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Rollback.spec (GF := GF) (hG := hG) := fun tx γ t v => by
  wp_start as Htx
  unfold ownTransaction
  icases Htx with ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, Htx⟩
  iNamedSuffix Htx "_t"
  unfold ownLocked
  iNamedSuffix Hlocked_t "_l"
  wp_auto
  have hdom : ∀ blk, (v.writes !! blk).isSome = (old !! blk).isSome := fun blk => by
    rw [Hlocked_l.old]
    split
    · rename_i h; rw [h]; exact (Hlocked_l.writes _ h).2.symm
    · rename_i h; simpa using h
  wp_apply wp_Rollback rm γ.recovery t old v.writes hdom $$ [$Hrm_t $Htx_t $Hwrites_l] as Hc
  ihave HR := ownLocked_release Hlocked_l (fun blk => (hdom blk).symm) (fun blk c h => by
      rw [Hlocked_l.old] at h
      split at h
      · exact Hlocked_l.length blk c (.inl h)
      · cases h) $$ Hparts_l Hc Hold_l
  wp_apply wp_Release cm γ.locks (lockResource γ) locks $$ [$Hcm_t $HR] as -
  wp_apply wp_unpinAll bl γ.recovery.buffer v.pins $$ [$Hbl_t] as -
  iapply HΦ
  itrivial

end proof

end Perennial
