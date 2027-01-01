/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.readLogRecord`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPageFromBytes
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetInt
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.MaxLength
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetBytes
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.wp_proof
    (wp_NewPageFromBytes : github_com.iasakura.verified_simple_db.simpledb.file.NewPageFromBytes.spec (GF := GF) (hG := hG))
    (wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetInt.spec (GF := GF) (hG := hG))
    (wp_GetString : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.spec (GF := GF) (hG := hG))
    (wp_MaxLength : github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.spec (GF := GF) (hG := hG))
    (wp_NewBlockId : github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.spec (GF := GF) (hG := hG))
    (wp_GetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.spec (GF := GF) (hG := hG) := by
  intro b r hfits
  wp_start as Hrec
  have h16 := hfits
  unfold LogRecord.Fits diskBlockSize at h16
  wp_auto
  wp_apply wp_NewPageFromBytes $$ [$Hrec] as %p Hp
  cases r with
  | checkpoint =>
    wp_apply wp_GetInt p _ (W64 0) (by simp only [LogRecord.encode, encodeInt_length]; word) $$ [$Hp] as Hp
    rw [LogRecord.intAt_op]
    iapply HΦ
    unfold ownLogRecord
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · itrivial
  | start t | commit t | rollback t =>
    wp_apply wp_GetInt p _ (W64 0)
      (by simp only [LogRecord.encode, List.length_append, encodeInt_length]; word) $$ [$Hp] as Hp
    rw [LogRecord.intAt_op]
    simp only [LogRecord.op]
    wp_auto
    wp_apply wp_GetInt p _ (W64 8)
      (by simp only [LogRecord.encode, List.length_append, encodeInt_length]; word) $$ [$Hp] as Hp
    rw [LogRecord.intAt_txnum rfl]
    iapply HΦ
    unfold ownLogRecord
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · itrivial
  | update t u =>
    have hl := LogRecord.encode_update_length t u
    rw [hl] at h16
    wp_apply wp_GetInt p _ (W64 0) (by rw [hl]; word) $$ [$Hp] as Hp
    rw [LogRecord.intAt_op]
    simp only [LogRecord.op]
    wp_auto
    wp_apply wp_GetInt p _ (W64 8) (by rw [hl]; word) $$ [$Hp] as Hp
    rw [LogRecord.intAt_txnum rfl]
    wp_apply wp_GetString p _ (W64 16)
      (by rw [show uint.nat (W64 16) = 16 from rfl, Update.intAt_filename, hl]; word) $$ [$Hp] as Hp
    rw [Update.bytesAt_filename hfits]
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    wp_apply wp_MaxLength
    generalize hpos : W64 16 + (W64 8 + W64 u.blk.Filename'.length) = pos
    have hp : uint.nat pos = u.pos := by subst hpos; unfold Update.pos; word
    have hp' : uint.nat pos = 24 + u.blk.Filename'.length := hp
    have hp8 : uint.nat (pos + W64 8) = u.pos + 8 := by rw [← hp]; word
    have hp16 : uint.nat (pos + W64 16) = u.pos + 16 := by rw [← hp]; word
    wp_apply wp_GetInt p _ pos (by rw [hl]; word) $$ [$Hp] as Hp
    rw [hp, Update.intAt_number]
    wp_apply wp_NewBlockId
    wp_apply wp_GetInt p _ (pos + W64 8) (by rw [hl]; word) $$ [$Hp] as Hp
    rw [hp8, Update.intAt_offset]
    wp_apply wp_GetBytes p _ (pos + W64 16) (by rw [hp16, Update.intAt_old, hl]; word) $$ [$Hp]
      as %old ⟨-, Hold, -⟩
    rw [hp16, Update.bytesAt_old hfits]
    iapply HΦ
    unfold ownLogRecord
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · simp only
      iframe Hold
      ipureintro; simp

end proof

end Perennial
