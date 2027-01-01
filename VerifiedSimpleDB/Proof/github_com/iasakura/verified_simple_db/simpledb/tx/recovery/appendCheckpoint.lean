/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.appendCheckpoint`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPage
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetInt
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetRange
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Append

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint.wp_proof
    (wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG))
    (wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG))
    (wp_GetRange : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.spec (GF := GF) (hG := hG))
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint.spec (GF := GF) (hG := hG) := by
  intro lm γ dir logfile
  iintro %Φ ⟨#Hpkg, #HisLm⟩ HAU
  have h : updateBytes (List.replicate 8 (W8 0)) 0 (encodeInt (W64 0)) =
      LogRecord.checkpoint.encode := by
    have h := updateBytes_zeros [] (encodeInt (W64 0)) (n := 8) (off := 0) rfl
    rw [encodeInt_length] at h
    exact h.trans (by rw [List.nil_append]; exact List.append_nil _)
  have hl : LogRecord.checkpoint.encode.length = 8 := encodeInt_length _
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_NewPage (W64 8) (by word) as %p Hp
  wp_apply wp_SetInt p _ (W64 0) (W64 0) (by rw [List.length_replicate]; word) $$ [$Hp] as Hp
  rw [h]
  wp_apply wp_GetRange p _ (W64 0) (W64 8) (by rw [hl]; word) $$ [$Hp] as %b ⟨-, Hb, -⟩
  rw [rangeAt_zero rfl hl]
  wp_apply wp_Append lm γ dir logfile b _ _ (LogRecord.fits_of_ne (r := .checkpoint) (by simp))
    $$ [$HisLm $Hb]
  imod HAU with ⟨%recs, Hlog, HcloseAU⟩
  imodintro
  iexists recs
  iframe Hlog
  iintro Hlog
  imod HcloseAU $$ Hlog with HΦ
  imodintro
  iintro %lsn ⟨-, Hlsn⟩
  wp_auto
  iapply HΦ $$ Hlsn

end proof

end Perennial
