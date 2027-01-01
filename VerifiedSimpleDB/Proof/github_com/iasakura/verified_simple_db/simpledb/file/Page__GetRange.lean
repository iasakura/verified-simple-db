/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).GetRange`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetRange

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false


noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.spec (GF := GF) (hG := hG) := fun p bs off len Hoff => by
  wp_start as Hpage
  iNamed Hpage
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  obtain ⟨hlen, hlen0⟩ := Hlen
  obtain ⟨hb, hlo, hhi⟩ := slice_bounds s.len off len bs.length hlen hlen0 Hoff
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb.1, hb.2.1, by omega⟩)]
  icases (ownSlice_slice _ _ s (DFrac.own 1) bs hb).1 $$ Hs with ⟨Hpre, Hmid, Hpost⟩
  wp_auto
  wp_apply wp_slice_make2 (V := w8) len as %b ⟨Hb, Hcap⟩
  · ipureintro; word
  wp_apply wp_slice_copy $$ [$Hb $Hmid] as %n ⟨-, Hb, Hmid⟩
  have hL : sint.nat len = uint.nat len := by word
  have hsub : subslice (sint.nat off) (sint.nat (off + len)) bs =
      rangeAt bs (uint.nat off) (uint.nat len) := by rw [hlo, hhi, rangeAt]
  have hsublen : (rangeAt bs (uint.nat off) (uint.nat len)).length = sint.nat len := by
    rw [hL]; exact rangeAt_length _ _ _ (by simp only [uint.nat, uint.Z] at Hoff ⊢; omega)
  rw [hsub]
  have hc : (rangeAt bs (uint.nat off) (uint.nat len)).take
        (List.replicate (sint.nat len) (_root_.Perennial.zero_val w8)).length ++
      (List.replicate (sint.nat len) (_root_.Perennial.zero_val w8)).drop
        (rangeAt bs (uint.nat off) (uint.nat len)).length =
      rangeAt bs (uint.nat off) (uint.nat len) := by
    rw [List.length_replicate, ← hsublen]; simp
  rw [hc]
  iapply HΦ
  iframe Hb Hcap
  unfold ownPage
  iexists s
  iframe Hbuf
  iapply (ownSlice_slice _ _ s (DFrac.own 1) bs hb).2
  rw [hsub]
  iframe

end proof

end Perennial
