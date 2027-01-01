/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.bufferList.unpinAll`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__unpinAll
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
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery
open github_com.iasakura.verified_simple_db.simpledb.tx

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpinAll.wp_proof
    (wp_Unpin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpinAll.spec (GF := GF) (hG := hG) := fun bl γ pins => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as Hbl
  unfold ownBufferList
  icases Hbl with ⟨%bm, %mb, %mp, %buffers, %dir, %logfile, Hbl⟩
  iNamedSuffix Hbl "_l"
  wp_auto
  -- `rest`: the buffers that are still pinned
  wp_apply (wp_map_for_range (fun keys i => iprop(∃ (rest : GMap BlockId Loc) (b : Loc),
      "bm_l" ∷ bl.[bufferList, go!"bm"] ↦ bm ∗
      "bl" ∷ bl_ptr ↦ bl ∗ "b" ∷ b_ptr ↦ b ∗
      "Hrest" ∷ ([∗map] blk ↦ b ∈ rest, ownPin γ b blk) ∗
      "%Hrest" ∷ ⌜0 ≤ i ∧ ∀ (j : Nat) (blk : BlockId), i ≤ j → keys[j]? = some blk →
        rest !! blk = buffers !! blk⌝))) $$ Hbuffers_l
  iintro %keys ⟨%Hmem, %Hsize, %Hnd⟩
  isplitl [bm_l bl b Hown_l]
  · iexists buffers, _
    iframe bm_l bl b Hown_l
    ipureintro; exact ⟨by omega, fun _ _ _ _ => rfl⟩
  isplitr
  · imodintro
    iintro %i %blk %b' ⟨%Hk, %Hlook⟩ ⟨%rest, %b0, bm_l, bl, b, Hrest, %h0, %Hrest⟩
    have hr : rest !! blk = some b' := by rw [Hrest i.toNat blk (by omega) Hk]; exact Hlook
    icases (BigSepM.bigSepM_delete hr).1 $$ Hrest with ⟨Hb, Hrest⟩
    wp_auto
    wp_apply wp_Unpin $$ [$HisBm_l $Hb]
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists GMap.delete blk rest, b'
    iframe bm_l bl b Hrest
    ipureintro
    refine ⟨by omega, fun j blk2 hj hj2 => ?_⟩
    have hne : blk ≠ blk2 := by
      rintro rfl
      have hlt : i.toNat < keys.length := (List.getElem?_eq_some_iff.1 Hk).1
      have := Hnd.eq_of_getElem?_eq hlt (Hk.trans hj2.symm)
      omega
    rw [GMap.lookup_delete_ne _ hne]
    exact Hrest j blk2 (by omega) hj2
  · iintro ⟨%rest, %b0, bm_l, bl, b, -, -⟩ Hbuffers_l
    wp_auto
    wp_apply (wp_map_clear (K := BlockId) (V := Loc)) $$ Hbuffers_l with Hbuffers_l
    wp_apply (wp_map_clear (K := BlockId) (V := w64)) $$ Hpins_l with Hpins_l
    iapply HΦ
    iexists bm, mb, mp, ∅, dir, logfile
    rw [GMap.fmap_empty]
    iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l
    isplitl
    · iapply BigSepM.bigSepM_empty.2
      itrivial
    ipureintro
    exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩

end proof

end Perennial
