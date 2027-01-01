/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.appendUpdate`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.MaxLength
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPage
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetInt
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetBytes
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetRange
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Append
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate.wp_proof
    (wp_MaxLength : github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.spec (GF := GF) (hG := hG))
    (wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG))
    (wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG))
    (wp_SetString : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.spec (GF := GF) (hG := hG))
    (wp_SetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.spec (GF := GF) (hG := hG))
    (wp_GetRange : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.spec (GF := GF) (hG := hG))
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate.spec (GF := GF) (hG := hG) := by
  intro lm γ dir logfile t u old dq hfits
  iintro %Φ ⟨#Hpkg, #HisLm, Hold⟩ HAU
  have hb := LogRecord.fits_update.mp hfits
  unfold diskBlockSize at hb
  have hl := LogRecord.encode_update_length t u
  ihave %hlen := ownSlice_len $$ Hold
  wp_func_call
  wp_call
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  wp_apply wp_MaxLength
  wp_apply wp_MaxLength
  have hlen' : old.len = W64 u.old.length := by word
  rw [hlen']
  generalize hpos : W64 16 + (W64 8 + W64 u.blk.Filename'.length) = pos
  generalize hsize : pos + W64 16 + (W64 8 + W64 u.old.length) = size
  have hp : uint.nat pos = 24 + u.blk.Filename'.length := by subst hpos; word
  have hs : uint.nat size = 48 + u.blk.Filename'.length + u.old.length := by subst hsize; word
  have hN : uint.nat size = (LogRecord.update t u).encode.length := by rw [hs, hl]
  have e1 : updateBytes (List.replicate (uint.nat size) (W8 0)) 0 (encodeInt (W64 4)) =
      encodeInt (W64 4) ++ List.replicate (uint.nat size - 8) (W8 0) := by
    have h := updateBytes_zeros [] (encodeInt (W64 4)) (n := uint.nat size) (off := 0) rfl
    rwa [encodeInt_length] at h
  have e2 := updateBytes_zeros (encodeInt (W64 4)) (encodeInt t) (n := uint.nat size - 8) (off := 8)
    (encodeInt_length _)
  have e3 := updateBytes_zeros (encodeInt (W64 4) ++ encodeInt t)
    (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename')
    (n := uint.nat size - 8 - (encodeInt t).length) (off := 16)
    (by simp only [List.length_append, encodeInt_length])
  have e4 := updateBytes_zeros (encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename')) (encodeInt u.blk.Number')
    (n := uint.nat size - 8 - (encodeInt t).length -
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename').length) (off := uint.nat pos)
    (by simp only [List.length_append, encodeInt_length, hp]; omega)
  have e5 := updateBytes_zeros (encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number')
    (encodeInt u.offset)
    (n := uint.nat size - 8 - (encodeInt t).length -
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename').length -
      (encodeInt u.blk.Number').length) (off := uint.nat (pos + W64 8))
    (by simp only [List.length_append, encodeInt_length]; word)
  have e6 := updateBytes_zeros (encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number' ++
      encodeInt u.offset) (encodeInt (W64 u.old.length) ++ u.old)
    (n := uint.nat size - 8 - (encodeInt t).length -
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename').length -
      (encodeInt u.blk.Number').length - (encodeInt u.offset).length)
    (off := uint.nat (pos + W64 16))
    (by simp only [List.length_append, encodeInt_length]; word)
  wp_apply wp_NewPage size (by word) as %p Hp
  wp_apply wp_SetInt p _ (W64 0) (W64 4) (by rw [List.length_replicate]; word) $$ [$Hp] as Hp
  rw [e1]
  wp_apply wp_SetInt p _ (W64 8) t
    (by simp only [List.length_append, List.length_replicate, encodeInt_length]; word) $$ [$Hp] as Hp
  rw [e2]
  wp_apply wp_SetString p _ (W64 16) u.blk.Filename'
    (by simp only [List.length_append, List.length_replicate, encodeInt_length]; word) $$ [$Hp] as Hp
  rw [e3]
  wp_apply wp_SetInt p _ pos u.blk.Number'
    (by simp only [List.length_append, List.length_replicate, encodeInt_length]; word) $$ [$Hp] as Hp
  rw [e4]
  wp_apply wp_SetInt p _ (pos + W64 8) u.offset
    (by simp only [List.length_append, List.length_replicate, encodeInt_length]; word) $$ [$Hp] as Hp
  rw [e5]
  wp_apply wp_SetBytes p _ (pos + W64 16) old u.old dq
    (by simp only [List.length_append, List.length_replicate, encodeInt_length]; word) $$ [$Hp $Hold]
    as ⟨Hp, Hold⟩
  rw [e6]
  have e7 : uint.nat size - 8 - (encodeInt t).length -
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename').length -
      (encodeInt u.blk.Number').length - (encodeInt u.offset).length -
      (encodeInt (W64 u.old.length) ++ u.old).length = 0 := by
    simp only [List.length_append, encodeInt_length]; omega
  rw [e7, List.replicate_zero, List.append_nil]
  rw [show encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number' ++
      encodeInt u.offset ++ (encodeInt (W64 u.old.length) ++ u.old) =
      (LogRecord.update t u).encode from rfl]
  wp_apply wp_GetRange p (LogRecord.update t u).encode (W64 0) size (by rw [hl]; word) $$ [$Hp]
    as %b ⟨-, Hb, -⟩
  rw [rangeAt_zero rfl hN.symm]
  wp_apply wp_Append lm γ dir logfile b _ _ hfits $$ [$HisLm $Hb]
  imod HAU with ⟨%recs, Hlog, HcloseAU⟩
  imodintro
  iexists recs
  iframe Hlog
  iintro Hlog
  imod HcloseAU $$ Hlog with HΦ
  imodintro
  iintro %lsn ⟨-, Hlsn⟩
  wp_auto
  iapply HΦ
  iframe Hold Hlsn

end proof

end Perennial
