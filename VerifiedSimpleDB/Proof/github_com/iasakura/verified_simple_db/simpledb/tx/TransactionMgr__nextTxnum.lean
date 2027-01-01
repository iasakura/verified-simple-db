/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.TransactionMgr.nextTxnum`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr__nextTxnum
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.github_com.goose_lang.std.std_core.SumAssumeNoOverflow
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.nextTxnum.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Sum : github_com.goose_lang.std.std_core.SumAssumeNoOverflow.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.nextTxnum.spec (GF := GF) (hG := hG) := fun tm γ => by
  wp_start as #Htm
  unfold isTransactionMgr
  icases Htm with ⟨%fm, %lm, %bm, %lt, %mu, %dir, %logfile, %γm, Htm⟩
  iNamed Htm
  wp_auto
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hown, HR⟩
  icases HR with ⟨%n, lastTxnum, Hnumbers⟩
  wp_auto
  wp_apply wp_Sum as %hsum
  have h1 : uint.nat (n + W64 1) = uint.nat n + 1 := by word
  iapply fupd_wp
  imod ownNumbers_next (by word) $$ Hnumbers with ⟨Hnumbers, Ht⟩
  imodintro
  wp_apply wp_Unlock $$ [$Hmu $Hown lastTxnum Hnumbers]
  · inext
    iexists _
    iframe lastTxnum
    rw [h1]
    iexact Hnumbers
  iapply HΦ
  rw [show W64 ((uint.nat n + 1 : Nat) : Int) = n + W64 1 by word]
  iframe Ht
  ipureintro
  intro h
  rw [h] at h1
  have : uint.nat (W64 0) = 0 := by word
  omega

end proof

end Perennial
