/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.ConcurrencyMgr.SLock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__SLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__SLock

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.wp_proof
    (wp_SLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.SLock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.spec (GF := GF) (hG := hG) := fun cm γ R _ locks blk => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as ⟨Hcm, #Hblk⟩
  icases (ownConcurrencyMgr_open _ _ _ _).1 $$ Hcm with ⟨%lt, %m, locktbl, locks, Hm, #Hlt, Hlocks⟩
  wp_auto
  wp_apply wp_map_lookup2 $$ Hm with Hm
  cases h : locks !! blk with
  | some k =>
    -- the transaction already has a lock on the block
    simp only [Option.map_some, Option.isSome_some, _root_.decide_true]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    iapply (ownConcurrencyMgr_open _ _ _ _).2
    iexists lt, m
    iframe locktbl locks Hm Hlt Hlocks
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, _root_.decide_false]
    wp_auto
    wp_apply wp_SLock lt γ R blk $$ [$Hlt $Hblk] as %ok Hk
    cases ok with
    | false =>
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply (ownConcurrencyMgr_open _ _ _ _).2
      iexists lt, m
      iframe locktbl locks Hm Hlt Hlocks
    | true =>
      simp only [↓reduceIte]
      icases Hk with ⟨Hk, HR⟩
      wp_auto
      wp_apply wp_mapInsert $$ Hm with Hm
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      iframe HR
      iapply (ownConcurrencyMgr_open _ _ _ _).2
      iexists lt, m
      rw [GMap.fmap_insert, show LockKind.slock.isXLock = false from rfl]
      iframe locktbl locks Hm Hlt
      iapply (BigSepM.bigSepM_insert h).2
      iframe Hk Hlocks

end proof

end Perennial
