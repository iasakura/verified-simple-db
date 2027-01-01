/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.bufferList.unpin`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__unpin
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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpin.wp_proof
    (wp_Unpin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpin.spec (GF := GF) (hG := hG) := fun bl γ pins blk hblk => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as Hbl
  unfold ownBufferList
  icases Hbl with ⟨%bm, %mb, %mp, %buffers, %dir, %logfile, Hbl⟩
  iNamedSuffix Hbl "_l"
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hblk
  obtain ⟨h1, h2⟩ := Hcount_l _ _ hn
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((Hdom_l blk).trans hblk)
  wp_auto
  wp_apply wp_map_lookup1 $$ Hpins_l with Hpins_l
  rw [hn, Option.map_some, Option.getD_some]
  wp_if_destruct
  · have hgt : 1 < n := by word
    wp_apply wp_mapInsert $$ Hpins_l with Hpins_l
    iapply HΦ
    iexists bm, mb, mp, buffers, dir, logfile
    rw [show removePin pins blk = pins.insert blk (n - 1) by
        unfold removePin; rw [hn, Option.getD_some, ite_eq_right (by omega)], GMap.fmap_insert,
      show W64 ((n - 1 : Nat) : Int) = W64 n - W64 1 by word]
    iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l Hown_l
    ipureintro
    refine ⟨fun blk' => ?_, fun blk' n' h' => ?_⟩
    · rw [GMap.lookup_insert_eq_iff]
      split
      · rename_i e; subst e; rw [hb]; rfl
      · exact Hdom_l blk'
    · rw [GMap.lookup_insert_eq_iff] at h'
      split at h'
      · obtain rfl := Option.some.inj h'; omega
      · exact Hcount_l _ _ h'
  · have he : n = 1 := by word
    wp_apply wp_map_lookup1 $$ Hbuffers_l with Hbuffers_l
    rw [hb, Option.getD_some]
    icases (BigSepM.bigSepM_delete hb).1 $$ Hown_l with ⟨Hb, Hown_l⟩
    wp_apply wp_Unpin $$ [$HisBm_l $Hb]
    wp_apply (wp_mapDelete (K := BlockId) (V := Loc)) $$ Hbuffers_l with Hbuffers_l
    wp_apply (wp_mapDelete (K := BlockId) (V := w64)) $$ Hpins_l with Hpins_l
    iapply HΦ
    iexists bm, mb, mp, GMap.delete blk buffers, dir, logfile
    rw [show removePin pins blk = GMap.delete blk pins by
        unfold removePin; rw [hn, Option.getD_some, ite_eq_left (by omega)], GMap.fmap_delete]
    iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l Hown_l
    ipureintro
    refine ⟨fun blk' => ?_, fun blk' n' h' => ?_⟩
    · rw [GMap.lookup_delete_iff, GMap.lookup_delete_iff]
      split
      · rfl
      · exact Hdom_l blk'
    · rw [GMap.lookup_delete_iff] at h'
      split at h'
      · cases h'
      · exact Hcount_l _ _ h'

end proof

end Perennial
