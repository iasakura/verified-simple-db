/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.FlushAll`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__FlushAll
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__flush

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_flush : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.spec (GF := GF) (hG := hG) := fun bm γ dir logfile t q mods Hmods => by
  wp_start as ⟨#Hbm, Hblks⟩
  unfold isBufferMgr
  icases Hbm with ⟨%mu, %cond, %bufs, %maxWait, %γm, %fm, Hbm⟩
  iNamed Hbm
  unfold isBufferPool
  icases Hpool with ⟨%pool, Hpool⟩
  iNamed Hpool
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbufferpool
  wp_auto
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  ihave %Hptrs := ownBufferMgr_ptrs $$ HR
  have hlen : sint.Z pool.len = bufs.length := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  ihave HI : (∃ (i : w64) (bv : Loc) (σ : BufferMgrState),
      "HR" ∷ ownBufferMgr bm γ dir logfile bufs σ ∗ "txnum" ∷ txnum_ptr ↦ t ∗
      "b" ∷ b_ptr ↦ bv ∗ "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z pool.len ∧ σ.Wf ∧
        ∀ (j : Nat) s, j < sint.nat i → σ.bufs[j]? = some s → s.txnum = t → t = W64 0⌝ : IProp GF)
      $$ [HR txnum b i]
  · iexists W64 0, _, σ
    iframe HR txnum b i
    ipureintro; exact ⟨by decide, by word, Hwf, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  clear Hwf Hptrs
  clear σ
  wp_for HI
  obtain ⟨Hi0, Hile, Hwf, Hflushed⟩ := Hi
  ihave %Hptrs := ownBufferMgr_ptrs $$ HR
  have hlen : sint.Z pool.len = σ.bufs.length := by rw [hlen, ← Hptrs, List.length_map]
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
    wp_auto
    ihave HR := HR $$ [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned]
    · iapply (ownBuffer_open _ _ _ _).2
      iexists p, blk1
      iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
      ipureintro; exact Hblkeq

    wp_if_destruct
    · wp_apply wp_flush _ _ _ _ _ _ _ _ Hwf hs $$ [$HR] as %fl ⟨HR, %H⟩
      wp_for_post
      iframe HΦ Hblks bm Hown
      iexists _, _, _
      iframe HR txnum b i
      ipureintro
      refine ⟨by word, by word, H.1, fun j u hj hu ht => ?_⟩
      rcases getElem?_set_some hu with ⟨-, rfl⟩ | ⟨hne, hu⟩
      · exact ht.symm
      · exact Hflushed j u (by word) hu ht
    · wp_for_post
      iframe HΦ Hblks bm Hown
      iexists _, _, σ
      iframe HR txnum b i
      ipureintro
      refine ⟨by word, by word, Hwf, fun j u hj hu ht => ?_⟩
      by_cases e : j = (sint.Z i).toNat
      · subst e
        obtain rfl : s = u := Option.some.inj (hs.symm.trans hu)
        exact absurd ht Hif
      · exact Hflushed j u (by word) hu ht
  · -- no buffer has a page that `t` changed last
    ihave %Hlk := ownBufferMgr_blocks mods $$ HR Hblks
    have Hdisk : ∀ m ∈ mods, (m.1, m.2) ∈ σ.flushed := fun m hm => by
      refine (Hwf.current _ _ (Hlk _ hm)).resolve_right fun ⟨j, s, hj, hb, htx⟩ => ?_
      obtain ⟨vs, v, hv, ht⟩ := Hmods _ hm
      obtain ⟨h, hh, Hs⟩ := Hwf.holds _ _ _ hj hb
      obtain ⟨vs', v', hv', -, ht'⟩ := Hs.page
      rw [Hlk _ hm] at hh
      obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp
        (hv.symm.trans ((Option.some.inj hh).trans hv'))
      have he : s.txnum = t := (ht' htx).symm.trans ht
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact htx (he.trans (Hflushed j s (by word) hj he))
    ihave #Hfl := ownBufferMgr_isFlushed Hdisk $$ HR
    wp_apply wp_Unlock $$ [$Hlock $Hown HR]
    · inext
      iexists σ
      iframe HR
      ipureintro; exact Hwf
    iapply HΦ
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Hblks Hfl

end proof

end Perennial
