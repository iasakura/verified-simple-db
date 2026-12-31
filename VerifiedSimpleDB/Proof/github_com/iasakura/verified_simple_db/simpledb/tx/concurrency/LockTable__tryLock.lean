/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.LockTable.tryLock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__tryLock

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.tryLock.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.tryLock.spec (GF := GF) (hG := hG) := fun lt m γ R _ locks blk k => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as ⟨#locks, H, Hpre⟩
  unfold ownLockTable
  iNamed H
  wp_auto
  wp_apply wp_map_lookup1 $$ Hm with Hm
  cases k with
  | xlock =>
    unfold beforeLock
    simp only [LockKind.isXLock]
    ihave %h := ownLocks_lookup $$ Hlocks Hpre
    obtain ⟨b, hb, hk, hwf⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, b = .shared n := by
      cases b with
      | shared n => exact ⟨n, rfl⟩
      | exclusive => exact absurd hk (by simp [BlockLocks.kind])
    rw [show (Option.map BlockLocks.val (locks !! blk)).getD (Perennial.zero_val w64) = W64 n by
      rw [hb]; rfl]
    obtain ⟨h1, h2⟩ := hwf
    wp_auto
    wp_if_destruct
    · -- another transaction has an slock
      iapply HΦ $$ %false %locks
      simp only [Bool.false_eq_true, ↓reduceIte]
      iframe Hm Hlocks Hpre
    · obtain rfl : n = 1 := by word
      iapply fupd_wp
      imod ownLocks_xlock hb $$ Hlocks Hpre with ⟨Hlocks, Hk, HR⟩
      imodintro
      wp_apply wp_mapInsert $$ Hm with Hm
      iapply HΦ $$ %true %(<[blk := .exclusive]> locks)
      unfold afterLock
      simp only [↓reduceIte]
      iframe Hlocks Hk HR
      rw [GMap.fmap_insert, show BlockLocks.exclusive.val = W64 (-1) from rfl]
      iexact Hm
  | slock =>
    unfold beforeLock
    simp only [LockKind.isXLock]
    ihave %hwf := ownLocks_wf $$ Hlocks
    cases hb : locks !! blk with
    | none =>
      rw [show (Option.map BlockLocks.val none).getD (Perennial.zero_val w64) = W64 0 from rfl]
      iapply fupd_wp
      imod ownLocks_slock_first hb $$ Hlocks Hpre with ⟨Hlocks, Hk, HR⟩
      imodintro
      wp_auto
      wp_apply wp_mapInsert $$ Hm with Hm
      iapply HΦ $$ %true %(<[blk := .shared 1]> locks)
      unfold afterLock
      simp only [↓reduceIte]
      iframe Hlocks Hk HR
      rw [GMap.fmap_insert, show (BlockLocks.shared 1).val = W64 0 + W64 1 by
        simp only [BlockLocks.val]; word]
      iexact Hm
    | some b =>
      rw [show (Option.map BlockLocks.val (some b)).getD (Perennial.zero_val w64) = b.val from rfl]
      cases b with
      | exclusive =>
        -- another transaction has the xlock
        simp only [BlockLocks.val]
        wp_auto
        iapply HΦ $$ %false %locks
        simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hm Hlocks Hpre
      | shared n =>
        simp only [BlockLocks.val]
        wp_auto
        obtain ⟨h1, h2⟩ := hwf _ _ hb
        rw [_root_.decide_eq_false (by word)]
        wp_auto
        wp_if_destruct
        · -- there are too many slocks to count one more
          iapply HΦ $$ %false %locks
          simp only [Bool.false_eq_true, ↓reduceIte]
          iframe Hm Hlocks Hpre
        · icases ownLocks_slock_next hb (by word) $$ Hlocks with ⟨Hlocks, Hk, HR⟩
          wp_apply wp_mapInsert $$ Hm with Hm
          iapply HΦ $$ %true %(<[blk := .shared (n + 1)]> locks)
          unfold afterLock
          simp only [↓reduceIte]
          iframe Hlocks Hk HR
          rw [GMap.fmap_insert, show (BlockLocks.shared (n + 1)).val = W64 n + W64 1 by
            simp only [BlockLocks.val]; word]
          iexact Hm

end proof

end Perennial
