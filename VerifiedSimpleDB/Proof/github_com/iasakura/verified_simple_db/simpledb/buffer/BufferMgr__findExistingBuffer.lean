/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.findExistingBuffer`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__findExistingBuffer

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId blockId_ext isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.findExistingBuffer.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.findExistingBuffer.spec (GF := GF) (hG := hG) := fun bm γ dir logfile bufs σ blk => by
  wp_start as ⟨#Hpool, HR⟩
  unfold isBufferPool
  icases Hpool with ⟨%pool, Hpool⟩
  iNamed Hpool
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbufferpool
  ihave %Hptrs := ownBufferMgr_ptrs $$ HR
  have hlen : sint.Z pool.len = σ.bufs.length := by
    rw [← Hptrs, List.length_map] at Hlen
    obtain ⟨h1, h2⟩ := Hlen; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  wp_auto

  ihave HI : (∃ (i : w64) (bv : Loc),
      "HR" ∷ ownBufferMgr bm γ dir logfile bufs σ ∗
      "res0" ∷ «$res0_ptr» ↦ (Perennial.zero_val Loc) ∗
      "blk" ∷ blk_ptr ↦ blk ∗ "b" ∷ b_ptr ↦ bv ∗ "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z pool.len ∧
        ∀ (j : Nat) s, j < sint.nat i → σ.bufs[j]? = some s → s.blk ≠ some blk⌝ : IProp GF)
      $$ [HR «$res0» blk b i]
  · iexists W64 0, _
    iframe HR «$res0» blk b i
    ipureintro; exact ⟨by decide, by word, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  wp_for HI
  wp_if_destruct
  · have hc : sint.Z i < sint.Z pool.len := Hif
    obtain ⟨s, hs⟩ : ∃ s, σ.bufs[(sint.Z i).toNat]? = some s :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index _ _ _ _ s.ptr (by omega) $$ [$Hbufferpool] as -
    · ipureintro; rw [← Hptrs, List.getElem?_map, hs]; rfl

    icases ownBufferMgr_get hs $$ HR with ⟨Hb, HR⟩
    icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned,
      Hblk, Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩

    cases hsb : s.blk.isSome
    · wp_auto
      ihave HR := HR $$ [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned]
      · iapply (ownBuffer_open _ _ _ _).2
        rw [hsb]
        iexists p, blk1
        iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
        ipureintro; exact Hblkeq
      wp_for_post
      iframe HΦ
      iexists _, _
      iframe HR res0 blk b i
      ipureintro
      refine ⟨by word, by word, fun j t hj ht => ?_⟩
      by_cases e : j = (sint.Z i).toNat
      · subst e
        obtain rfl : s = t := Option.some.inj (hs.symm.trans ht)
        intro h; rw [h] at hsb; simp at hsb
      · exact Hi.2.2 j t (by word) ht

    · obtain ⟨blk', hblk'⟩ := Option.isSome_iff_exists.mp hsb
      obtain rfl := Hblkeq _ hblk'
      wp_auto
      have hptr : s.ptr ∈ bufs := Hptrs ▸ List.mem_map_of_mem (List.mem_of_getElem? hs)
      ihave HR := HR $$ [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned]
      · iapply (ownBuffer_open _ _ _ _).2
        rw [hsb]
        iexists p, blk1
        iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
        ipureintro; exact Hblkeq
      by_cases h1 : blk1.Filename' = blk.Filename'
      · rw [decide_eq_true h1]
        wp_auto
        wp_if_destruct
        · wp_for_post
          iapply HΦ $$ %s.ptr
          iframe HR
          ipureintro
          exact .inl ⟨_, s, hs, rfl, Hnull _ hptr,
            hblk'.trans (congrArg some (blockId_ext h1 (congrArg uint.nat Hif)))⟩
        · wp_for_post
          iframe HΦ
          iexists _, _
          iframe HR res0 blk b i
          ipureintro
          refine ⟨by word, by word, fun j t hj ht => ?_⟩
          by_cases e : j = (sint.Z i).toNat
          · subst e
            obtain rfl : s = t := Option.some.inj (hs.symm.trans ht)
            exact fun h => Hif (congrArg _ (Option.some.inj (hblk'.symm.trans h)))
          · exact Hi.2.2 j t (by word) ht

      · rw [decide_eq_false h1]
        wp_auto
        wp_for_post
        iframe HΦ
        iexists _, _
        iframe HR res0 blk b i
        ipureintro
        refine ⟨by word, by word, fun j t hj ht => ?_⟩
        by_cases e : j = (sint.Z i).toNat
        · subst e
          obtain rfl : s = t := Option.some.inj (hs.symm.trans ht)
          exact fun h => h1 (congrArg _ (Option.some.inj (hblk'.symm.trans h)))
        · exact Hi.2.2 j t (by word) ht

  · iapply HΦ $$ %null
    iframe HR
    ipureintro
    refine .inr ⟨rfl, fun j t ht => Hi.2.2 j t ?_ ht⟩
    have hc : ¬ sint.Z i < sint.Z pool.len := Hif
    have := (List.getElem?_eq_some_iff.mp ht).1
    word

end proof

end Perennial
