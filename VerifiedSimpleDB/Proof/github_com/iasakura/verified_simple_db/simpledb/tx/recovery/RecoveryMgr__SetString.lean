/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.SetString`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__SetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.MaxLength
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__logUpdate
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__SetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverySteps
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetString.wp_proof
    (wp_MaxLength : github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.spec (GF := GF) (hG := hG))
    (wp_logUpdate : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.logUpdate.spec (GF := GF) (hG := hG))
    (wp_SetString : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetString.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetString.spec (GF := GF) (hG := hG) := by
  intro rm γ t old b blk off str w c hw hoff hname
  wp_start as ⟨#Hrm, Htx, Hpin, Hc⟩
  iapply fupd_wp
  imod isRecoveryMgr_length $$ Hrm Hc with ⟨%hlen, Hc⟩
  imodintro
  unfold diskBlockSize at hoff hname hlen
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  wp_apply wp_MaxLength
  have hl : (rangeAt c (uint.nat off) (uint.nat (W64 8 + W64 str.length))).length = uint.nat (W64 8 + W64 str.length) :=
    rangeAt_length _ _ _ (by rw [hlen]; word)
  wp_apply wp_logUpdate rm γ t old b blk off (W64 8 + W64 str.length) w c hw (by unfold diskBlockSize; word)
    (by unfold diskBlockSize; word)
    $$ [$Hrm $Htx $Hpin $Hc] as %lsn %l ⟨#Hlsn, Hpending, Hpin, Hc⟩
  unfold isRecoveryMgr isRecovery
  iNamed Hrm
  iNamed Hrec
  wp_auto
  wp_apply wp_SetString b γ.buffer blk off t lsn str l (by unfold diskBlockSize; exact hoff) Ht0 $$ [$Hpin $Hlsn]
  imod inv_acc_timeless (E := ⊤ \ ↑bufN) (N := recN) (by unfold recN bufN; solve_ndisj) $$ Hinv
    with ⟨HI, HcloseI⟩
  icases recoveryInv_write $$ HI Hpending Hc Hlsn with ⟨%vs, %v, %hv, Hb, HI⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists vs, v
  iframe Hb
  iintro Hb
  imod Hmask
  imod HI $$ %(encodeInt (W64 str.length) ++ str) [] Hb with ⟨HI, Htx, Hc⟩
  · ipureintro
    refine Eq.trans ?_ hl.symm
    rw [List.length_append, encodeInt_length]; word
  imod HcloseI $$ HI
  imodintro
  iintro Hpin
  wp_auto
  iapply HΦ
  iframe Htx Hpin Hc

end proof

end Perennial
