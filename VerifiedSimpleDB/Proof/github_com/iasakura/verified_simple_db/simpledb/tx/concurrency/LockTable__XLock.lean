/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.XLock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__XLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__lock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId)
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.XLock.wp_proof
    (wp_lock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.lock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.XLock.spec (GF := GF) (hG := hG) := fun lt γ R _ blk => by
  wp_start as ⟨#Hlt, H⟩
  wp_auto
  have wp_lock := wp_lock lt γ R blk .xlock
  simp only [LockKind.isXLock] at wp_lock
  wp_apply wp_lock $$ [$Hlt H] as %ok H
  · unfold beforeLock
    iexact H
  iapply HΦ
  unfold afterLock beforeLock
  cases ok with
  | true => simp only [↓reduceIte]; iexact H
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; iexact H

end proof

end Perennial
