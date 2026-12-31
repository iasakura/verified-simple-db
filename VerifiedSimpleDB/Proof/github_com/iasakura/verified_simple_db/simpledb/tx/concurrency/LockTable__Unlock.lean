/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.Unlock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__Unlock
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.Cond__Broadcast

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId intoValInj_blockId)
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.Unlock.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Broadcast : sync.Cond.Broadcast.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.Unlock.spec (GF := GF) (hG := hG) := fun lt γ R _ blk k => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as ⟨#Hlt, Hk, HRblk⟩
  unfold isLockTable
  icases Hlt with ⟨%mu, %cond, %m, %maxWait, %γm, Hlt⟩
  iNamed Hlt
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HL⟩
  icases HL with ⟨%locks, HL⟩
  unfold ownLockTable
  iNamed HL
  ihave %h := ownLocks_lookup $$ Hlocks Hk
  obtain ⟨b, hb, rfl, hwf⟩ := h
  wp_apply wp_map_lookup1 $$ Hm with Hm
  rw [hb, show (Option.map BlockLocks.val (some b)).getD (Perennial.zero_val w64) = b.val from rfl]
  wp_join iprop(∃ locks' : GMap BlockId BlockLocks,
    "Hm" ∷ m ↦$ GMap.fmap BlockLocks.val locks' ∗ "Hlocks" ∷ ownLocks γ R locks' ∗
    "lt" ∷ lt_ptr ↦ lt) with [Hm Hlocks lt Hk HRblk blk val] as H
  · -- other transactions still have slocks
    cases b with
    | exclusive => exact absurd Hif (by simp only [BlockLocks.val]; word)
    | shared n =>
      simp only [BlockLocks.val] at Hif ⊢
      simp only [BlockLocks.kind, LockKind.frac]
      obtain ⟨h1, h2⟩ := hwf
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      wp_apply wp_mapInsert $$ Hm with Hm
      ihave Hlocks := ownLocks_unlock_next hb ⟨by word, h2⟩ $$ Hlocks Hk HRblk
      isplitr
      · ipureintro; rfl
      iexists _
      iframe Hlocks lt
      rw [GMap.fmap_insert, show (BlockLocks.shared n).val = W64 ((n + 1 : Nat) : Int) - W64 1 by
        simp only [BlockLocks.val]; word]
      iexact Hm
  · have hlast : locks !! blk =
        some (match b.kind with | .slock => .shared 1 | .xlock => .exclusive) := by
      cases b with
      | exclusive => exact hb
      | shared n =>
        simp only [BlockLocks.val] at Hif
        obtain ⟨h1, h2⟩ := hwf
        obtain rfl : n = 1 := by word
        exact hb
    iapply fupd_wp
    imod ownLocks_unlock_last hlast $$ Hlocks Hk HRblk with Hlocks
    imodintro
    wp_apply (wp_mapDelete (K := BlockId) (V := w64)) $$ Hm with Hm
    isplitr
    · ipureintro; rfl
    iexists _
    iframe Hlocks lt
    rw [GMap.fmap_delete]
    iexact Hm
  icases H with ⟨%locks', H⟩
  iNamed H
  wp_auto
  wp_apply wp_Broadcast $$ [$Hcond]
  wp_apply wp_Unlock $$ [$Hlock $Hown Hm Hlocks]
  · inext
    iexists locks'
    iframe Hm Hlocks
  iapply HΦ
  itrivial

end proof

end Perennial
