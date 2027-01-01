/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.bufferList.pin`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__pin
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Pin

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.pin.wp_proof
    (wp_Pin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.pin.spec (GF := GF) (hG := hG) := fun bl γ pins blk => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as ⟨Hbl, #Hblk⟩
  unfold ownBufferList
  icases Hbl with ⟨%bm, %mb, %mp, %buffers, %dir, %logfile, Hbl⟩
  iNamedSuffix Hbl "_l"
  wp_auto
  wp_apply wp_map_lookup1 $$ Hpins_l with Hpins_l
  obtain ⟨n, hn⟩ : ∃ n, n = (pins !! blk).getD 0 := ⟨_, rfl⟩
  have hn' : ((pins !! blk).map fun n : Nat => W64 n).getD (Perennial.zero_val w64) = W64 n := by
    rw [hn]; cases pins !! blk <;> rfl
  have hlt : n < 2 ^ 64 := by
    rw [hn]
    cases h : pins !! blk with
    | none => simp
    | some n => exact (Hcount_l _ _ h).2
  rw [hn']
  have hcount : n + 1 < 2 ^ 64 → ∀ blk' n', addPin pins blk !! blk' = some n' → 1 ≤ n' ∧ n' < 2 ^ 64 := by
    intro h blk' n' h'
    unfold addPin at h'
    rw [GMap.lookup_insert_eq_iff, ← hn] at h'
    split at h'
    · obtain rfl := Option.some.inj h'; omega
    · exact Hcount_l _ _ h'
  wp_if_destruct
  · iapply HΦ $$ %false
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists bm, mb, mp, buffers, dir, logfile
    iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l Hown_l
    ipureintro
    exact ⟨Hdom_l, Hcount_l⟩
  wp_if_destruct
  · have h0 : n = 0 := by word
    wp_apply wp_Pin $$ [$HisBm_l $Hblk] as %b %ok Hb
    cases ok with
    | false =>
      wp_auto
      iapply HΦ $$ %false
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexists bm, mb, mp, buffers, dir, logfile
      iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l Hown_l
      ipureintro
      exact ⟨Hdom_l, Hcount_l⟩
    | true =>
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_mapInsert $$ Hbuffers_l with Hbuffers_l
      wp_apply wp_mapInsert $$ Hpins_l with Hpins_l
      have hp : pins !! blk = none := by
        cases h : pins !! blk with
        | none => rfl
        | some n' => have := (Hcount_l _ _ h).1; rw [h] at hn; simp at hn; omega
      have hb : buffers !! blk = none := by
        have := Hdom_l blk; rw [hp] at this; simpa using this
      iapply HΦ $$ %true
      iexists bm, mb, mp, buffers.insert blk b, dir, logfile
      simp only [↓reduceIte]
      rw [show addPin pins blk = pins.insert blk (n + 1) by unfold addPin; rw [hn], GMap.fmap_insert,
        show W64 ((n + 1 : Nat) : Int) = W64 n + W64 1 by word]
      iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l
      isplitl
      · iapply (BigSepM.bigSepM_insert hb).2
        iframe Hb Hown_l
      ipureintro
      have h1 := hcount (by omega)
      rw [show addPin pins blk = pins.insert blk (n + 1) by unfold addPin; rw [hn]] at h1
      refine ⟨fun blk' => ?_, h1⟩
      rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
      split
      · rfl
      · exact Hdom_l blk'
  · wp_apply wp_mapInsert $$ Hpins_l with Hpins_l
    have hlt' : n + 1 < 2 ^ 64 := by word
    iapply HΦ $$ %true
    iexists bm, mb, mp, buffers, dir, logfile
    simp only [↓reduceIte]
    rw [show addPin pins blk = pins.insert blk (n + 1) by unfold addPin; rw [hn], GMap.fmap_insert,
      show W64 ((n + 1 : Nat) : Int) = W64 n + W64 1 by word]
    iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l Hown_l
    ipureintro
    have h1 := hcount hlt'
    rw [show addPin pins blk = pins.insert blk (n + 1) by unfold addPin; rw [hn]] at h1
    refine ⟨fun blk' => ?_, h1⟩
    rw [GMap.lookup_insert_eq_iff]
    split
    · rename_i e; subst e
      rw [Hdom_l]
      cases h : pins !! blk with
      | some _ => rfl
      | none => rw [h] at hn; simp at hn; subst hn; exact absurd rfl (by assumption)
    · exact Hdom_l blk'

end proof

end Perennial
