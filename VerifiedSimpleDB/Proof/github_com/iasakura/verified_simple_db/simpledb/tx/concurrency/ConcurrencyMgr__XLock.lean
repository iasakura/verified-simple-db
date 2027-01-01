/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.ConcurrencyMgr.XLock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__XLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__SLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__XLock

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.wp_proof
    (wp_SLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.spec (GF := GF) (hG := hG))
    (wp_XLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.XLock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.spec (GF := GF) (hG := hG) := fun cm γ R HRes locks blk => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as ⟨Hcm, #Hblk⟩
  icases (ownConcurrencyMgr_open _ _ _ _).1 $$ Hcm with ⟨%lt, %m, locktbl, locks, Hm, #Hlt, Hlocks⟩
  wp_auto
  wp_apply wp_map_lookup1 $$ Hm with Hm
  ihave Hcm : ownConcurrencyMgr cm γ R locks $$ [locktbl locks Hm Hlocks]
  · iapply (ownConcurrencyMgr_open _ _ _ _).2
    iexists lt, m
    iframe locktbl locks Hm Hlt Hlocks
  iclear Hlt
  clear lt m
  by_cases hx : locks !! blk = some .xlock
  · -- the transaction already has the xlock
    rw [hx, show (Option.map LockKind.isXLock (some .xlock)).getD (Perennial.zero_val Bool) = true
      from rfl]
    wp_auto
    iapply HΦ $$ %true
    simp only [↓reduceIte]
    rw [GMap.insert_id locks blk .xlock hx]
    iframe Hcm
  rw [show (Option.map LockKind.isXLock (locks !! blk)).getD (Perennial.zero_val Bool) = false by
    cases h : locks !! blk with
    | none => rfl
    | some k => cases k with
      | slock => rfl
      | xlock => exact absurd h hx]
  wp_auto
  wp_apply wp_SLock cm γ R locks blk $$ [$Hcm $Hblk] as %ok Hcm
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    ileft
    iexact Hcm
  | true =>
    -- now the transaction has an slock; `Hold` is what the locks protect, if this slock is new
    simp only [↓reduceIte]
    ihave Hcm : (∃ locks1 : GMap BlockId LockKind,
        "%Hlocks1" ∷ ⌜locks1 !! blk = some .slock ∧
          (<[blk := .xlock]> locks1 : GMap BlockId LockKind) = <[blk := .xlock]> locks⌝ ∗
        "Hcm" ∷ ownConcurrencyMgr cm γ R locks1 ∗
        "Hold" ∷ ((⌜locks !! blk = none ∧ locks1 = <[blk := .slock]> locks⌝ ∗ R blk slockFrac) ∨
          ⌜locks !! blk = some .slock ∧ locks1 = locks⌝) : IProp GF) $$ [Hcm]
    · cases h : locks !! blk with
      | none =>
        icases Hcm with ⟨Hcm, HR⟩
        iexists _
        iframe Hcm
        isplitr
        · ipureintro; exact ⟨by simp, GMap.insert_insert _ _ _ _⟩
        ileft
        iframe HR
        ipureintro; exact ⟨rfl, rfl⟩
      | some k =>
        obtain rfl : k = .slock := by
          cases k with
          | slock => rfl
          | xlock => exact absurd h hx
        iexists _
        iframe Hcm
        isplitr
        · ipureintro; exact ⟨h, rfl⟩
        iright
        ipureintro; exact ⟨rfl, rfl⟩
    icases Hcm with ⟨%locks1, Hcm⟩
    iNamed Hcm
    obtain ⟨h1, h2⟩ := Hlocks1
    icases (ownConcurrencyMgr_open _ _ _ _).1 $$ Hcm with
      ⟨%lt, %m, locktbl, locks, Hm, #Hlt, Hlocks⟩
    icases BigSepM.bigSepM_insert_acc h1 $$ Hlocks with ⟨Hk, Hlocks⟩
    wp_auto
    wp_apply wp_XLock lt γ R blk $$ [$Hlt $Hk] as %ok Hk
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      ihave Hlocks : ([∗map] b ↦ k ∈ (<[blk := .slock]> locks1 : GMap BlockId LockKind),
          ownLock γ b k) $$ [Hlocks Hk]
      · iapply Hlocks
        iexact Hk
      rw [GMap.insert_id locks1 blk .slock h1]
      ihave Hcm : ownConcurrencyMgr cm γ R locks1 $$ [locktbl locks Hm Hlocks]
      · iapply (ownConcurrencyMgr_open _ _ _ _).2
        iexists lt, m
        iframe locktbl locks Hm Hlt Hlocks
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hold with (⟨%h, HR⟩ | %h)
      · iright
        rw [h.2]
        iframe Hcm HR
        ipureintro; exact h.1
      · ileft
        rw [h.2]
        iexact Hcm
    | true =>
      simp only [↓reduceIte]
      icases Hk with ⟨Hk, HR⟩
      ihave Hlocks : ([∗map] b ↦ k ∈ (<[blk := .xlock]> locks1 : GMap BlockId LockKind),
          ownLock γ b k) $$ [Hlocks Hk]
      · iapply Hlocks
        iexact Hk
      wp_auto
      wp_apply wp_mapInsert $$ Hm with Hm
      iapply HΦ $$ %true
      simp only [↓reduceIte]
      isplitl [locktbl locks Hm Hlocks]
      · iapply (ownConcurrencyMgr_open _ _ _ _).2
        iexists lt, m
        rw [← h2, GMap.fmap_insert, show LockKind.xlock.isXLock = true from rfl]
        iframe locktbl locks Hm Hlt Hlocks
      · icases Hold with (⟨%h, Hold⟩ | %h)
        · -- the two parts are `R blk 1`
          rw [h.1, ← restFrac_one]
          iapply (HRes.divide _ _ _).2
          iframe HR Hold
        · rw [h.1]
          iexact HR

end proof

end Perennial
