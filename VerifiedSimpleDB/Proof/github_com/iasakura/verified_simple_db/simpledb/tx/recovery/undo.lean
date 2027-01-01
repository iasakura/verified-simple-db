/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery.undo`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Pin
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__SetRange
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Unpin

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.wp_proof
    (wp_Pin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.spec (GF := GF) (hG := hG))
    (wp_SetRange : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetRange.spec (GF := GF) (hG := hG))
    (wp_Unpin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.spec (GF := GF) (hG := hG) := by
  intro bm γ dir logfile v t t' u rs hu ht0
  iintro %Φ ⟨#Hpkg, #HisBm, #Hblk, #Hzero, Hv⟩ HAU
  unfold ownLogRecord
  icases Hv with ⟨-, ⟨%hblk, %hoff⟩, Hold⟩
  wp_func_call
  wp_call
  wp_auto
  rw [hblk]
  wp_apply wp_Pin bm γ dir logfile u.blk $$ [$HisBm $Hblk] as %b %ok Hpin
  ihave HI : (∃ (b : Loc) (ok : Bool), "b" ∷ b_ptr ↦ b ∗ "ok" ∷ ok_ptr ↦ ok ∗
      "Hpin" ∷ (if ok then ownPin γ b u.blk else True) : IProp GF) $$ [b ok Hpin]
  · iexists b, ok
    iframe b ok Hpin
  clear b ok
  wp_for HI
  cases ok with
  | false =>
    simp only [Bool.not_false, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [hblk]
    wp_apply wp_Pin bm γ dir logfile u.blk $$ [$HisBm $Hblk] as %b %ok Hpin
    wp_for_post
    iframe HAU Hold txnum r bm
    iexists b, ok
    iframe b ok Hpin
  | true =>
    simp only [Bool.not_true, false_neq_true, _root_.decide_false, _root_.decide_true,
      Bool.false_eq_true, ↓reduceIte]
    wp_auto
    rw [hoff]
    wp_apply wp_SetRange b γ u.blk u.offset t (W64 0) v.old' u.old _ rs hu ht0
      $$ [$Hpin $Hzero $Hold]
    imod HAU with ⟨%vs, %v0, Hb, HcloseAU⟩
    imodintro
    iexists vs, v0
    iframe Hb
    iintro Hb
    imod HcloseAU $$ Hb with HΦ
    imodintro
    iintro ⟨Hpin, -⟩
    wp_auto
    wp_apply wp_Unpin bm γ dir logfile b u.blk $$ [$HisBm $Hpin]
    iapply HΦ
    itrivial

end proof

end Perennial
