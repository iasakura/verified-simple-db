/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.appendTxRecord`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord.wp_proof
    (wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG))
    (wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG))
    (wp_GetRange : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.spec (GF := GF) (hG := hG))
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord.spec (GF := GF) (hG := hG) := by
  intro lm γ dir logfile t r hr
  iintro %Φ ⟨#Hpkg, #HisLm⟩ HAU
  have he : encodeInt r.op ++ encodeInt t = r.encode := by rcases hr with rfl | rfl | rfl <;> rfl
  have h1 : updateBytes (List.replicate 16 (W8 0)) 0 (encodeInt r.op) =
      encodeInt r.op ++ List.replicate 8 (W8 0) := by
    have h := updateBytes_zeros [] (encodeInt r.op) (n := 16) (off := 0) rfl
    simpa [encodeInt_length] using h
  have h2 : updateBytes (encodeInt r.op ++ List.replicate 8 (W8 0)) 8 (encodeInt t) =
      r.encode := by
    have h := updateBytes_zeros (encodeInt r.op) (encodeInt t) (n := 8) (off := 8) (encodeInt_length _)
    simpa [encodeInt_length, he] using h
  have hl : r.encode.length = 16 := by
    rw [← he, List.length_append, encodeInt_length, encodeInt_length]
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_NewPage (W64 16) (by word) as %p Hp
  wp_apply wp_SetInt p _ (W64 0) r.op (by rw [List.length_replicate]; word) $$ [$Hp] as Hp
  rw [h1]
  wp_apply wp_SetInt p _ (W64 8) t
    (by rw [List.length_append, encodeInt_length, List.length_replicate]; word) $$ [$Hp] as Hp
  rw [h2]
  wp_apply wp_GetRange p _ (W64 0) (W64 16) (by rw [hl]; word) $$ [$Hp] as %b ⟨-, Hb, -⟩
  rw [rangeAt_zero rfl hl]
  wp_apply wp_Append lm γ dir logfile b _ _
    (LogRecord.fits_of_ne (r := r) (by rcases hr with rfl | rfl | rfl <;> simp)) $$ [$HisLm $Hb]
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
