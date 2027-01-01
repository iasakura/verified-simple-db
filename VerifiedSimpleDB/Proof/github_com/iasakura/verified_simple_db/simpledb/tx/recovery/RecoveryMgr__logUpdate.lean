/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.logUpdate`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__logUpdate
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__GetRange
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.logUpdate.wp_proof
    (wp_GetRange : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetRange.spec (GF := GF) (hG := hG))
    (wp_appendUpdate : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.logUpdate.spec (GF := GF) (hG := hG) := by
  intro rm γ t old b blk off len w c hw hoff hname
  wp_start as ⟨#Hrm, Htx, Hpin, Hc⟩
  unfold isRecoveryMgr isRecovery
  iNamed Hrm
  iNamed Hrec
  iapply fupd_wp
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  ihave %hlen := recoveryInv_length $$ HI Hc
  imod HcloseI $$ HI
  imodintro
  have hl : (rangeAt c (uint.nat off) (uint.nat len)).length = uint.nat len :=
    rangeAt_length _ _ _ (by rw [hlen]; exact hoff)
  have hfits : (LogRecord.update t ⟨blk, off, rangeAt c (uint.nat off) (uint.nat len)⟩).Fits := by
    rw [LogRecord.fits_update, hl]; show 64 + blk.Filename'.length + _ ≤ _; omega
  wp_auto
  wp_apply wp_GetRange b γ.buffer blk off len hoff $$ [$Hpin]
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  unfold ownContents
  icases Hc with ⟨%vs, %v, Hb, %hc, Hw⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _, vs, v
  iframe Hb
  iintro Hb
  imod Hmask
  imodintro
  iintro %bs ⟨Hpin, Hbs⟩
  rw [hc]
  ihave Hc : ownContents γ blk 1 w c $$ [Hb Hw]
  · unfold ownContents
    iexists vs, v
    iframe Hb Hw
    ipureintro; exact hc
  wp_auto
  wp_apply wp_appendUpdate lm γ.buffer.log dir logfile t
    ⟨blk, off, rangeAt c (uint.nat off) (uint.nat len)⟩ bs _ hfits $$ [$HisLm $Hbs]
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod inv_acc_timeless (E := ⊤) (N := recN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  icases recoveryInv_logUpdate (u := ⟨blk, off, rangeAt c (uint.nat off) (uint.nat len)⟩) hw
    (by unfold Update.InBlock; rw [hl]; exact hoff) (by rw [hl]) hfits $$ HI Htx Hc
    with ⟨%recs, Hlog, HI⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hlog
  iintro Hlog
  imod Hmask
  imod HI $$ Hlog with ⟨HI, Hpending, Hc⟩
  imod HcloseI $$ HI
  imodintro
  iintro %lsn ⟨#Hlsn, -⟩
  wp_auto
  iapply HΦ
  unfold ownContents
  iframe Hlsn Hpending Hpin Hc

end proof

end Perennial
