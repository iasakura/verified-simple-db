/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.ConcurrencyMgr.Release`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__Release
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__Unlock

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.Release.wp_proof
    (wp_Unlock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.Unlock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.Release.spec (GF := GF) (hG := hG) := fun cm γ R _ locks => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as ⟨Hcm, HR⟩
  icases (ownConcurrencyMgr_open _ _ _ _).1 $$ Hcm with ⟨%lt, %m, locktbl, locks, Hm, #Hlt, Hlocks⟩
  wp_auto
  ihave Hrest : ([∗map] blk ↦ k ∈ locks, ownLock γ blk k ∗ R blk k.frac) $$ [Hlocks HR]
  · rw [BigSepM.bigSepM_sep_eq]
    iframe Hlocks HR
  -- `rest`: the locks that the transaction still has
  wp_apply (wp_map_for_range (fun keys i => iprop(∃ (rest : GMap BlockId LockKind) (blk : BlockId),
      "locktbl" ∷ cm.[ConcurrencyMgr, go!"locktbl"] ↦ lt ∗
      "cm" ∷ cm_ptr ↦ cm ∗ "blk" ∷ blk_ptr ↦ blk ∗
      "Hrest" ∷ ([∗map] blk ↦ k ∈ rest, ownLock γ blk k ∗ R blk k.frac) ∗
      "%Hrest" ∷ ⌜0 ≤ i ∧ ∀ (j : Nat) (blk : BlockId), i ≤ j → keys[j]? = some blk →
        rest !! blk = locks !! blk⌝))) $$ Hm
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [locktbl cm blk Hrest]
  · iexists locks, _
    iframe locktbl cm blk Hrest
    ipureintro; exact ⟨by omega, fun _ _ _ _ => rfl⟩
  isplitr
  · imodintro
    iintro %i %blk %v ⟨%Hk, %Hlook⟩ ⟨%rest, %blk', locktbl, cm, blk, Hrest, %h0, %Hrest⟩
    obtain ⟨k, -, hk⟩ := (GMap.lookup_fmap_Some _ _ _ _).1 Hlook
    have hr : rest !! blk = some k := by
      rw [Hrest i.toNat blk (by omega) Hk]; exact hk
    icases (BigSepM.bigSepM_delete hr).1 $$ Hrest with ⟨⟨Hk, HR⟩, Hrest⟩
    wp_auto
    wp_apply wp_Unlock lt γ R blk k $$ [$Hlt $Hk $HR]
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists GMap.delete blk rest, blk
    iframe locktbl cm blk Hrest
    ipureintro
    refine ⟨by omega, fun j blk2 hj hj2 => ?_⟩
    have hne : blk ≠ blk2 := by
      rintro rfl
      have hlt : i.toNat < keys.length := (List.getElem?_eq_some_iff.1 Hk).1
      have := Hnd.eq_of_getElem?_eq hlt (Hk.trans hj2.symm)
      omega
    rw [GMap.lookup_delete_ne _ hne]
    exact Hrest j blk2 (by omega) hj2
  · iintro ⟨%rest, %blk, locktbl, cm, blk, -, -⟩ Hm
    wp_auto
    wp_apply (wp_map_clear (K := BlockId) (V := Bool)) $$ Hm with Hm
    iapply HΦ
    iapply (ownConcurrencyMgr_open _ _ _ _).2
    iexists lt, m
    rw [GMap.fmap_empty]
    iframe locktbl locks Hm Hlt
    iapply BigSepM.bigSepM_empty.2
    itrivial

end proof

end Perennial
