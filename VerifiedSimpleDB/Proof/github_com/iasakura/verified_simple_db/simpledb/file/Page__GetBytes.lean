/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).GetBytes`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetBytes
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetInt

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.wp_proof
    (wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetInt.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.spec (GF := GF) (hG := hG) := fun p bs off Hoff => by
  wp_start as Hpage
  wp_auto
  wp_apply wp_GetInt p bs off (by word) $$ [$Hpage] as Hpage
  iNamed Hpage
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  obtain ⟨hlen, hlen0⟩ := Hlen
  have hbl : (bs.length : Int) < 2 ^ 63 := by rw [hlen]; word
  have hoff8 : uint.Z (off + W64 8) = uint.Z off + 8 := by word
  have hoff8n : uint.nat (off + W64 8) = uint.nat off + 8 := by
    simp only [uint.nat, uint.Z] at hoff8 ⊢; omega
  obtain ⟨hb, hlo, hhi⟩ := slice_bounds s.len (off + W64 8) (intAt bs (uint.nat off)) bs.length
    hlen hlen0 (by rw [hoff8]; exact Hoff)
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb.1, hb.2.1, by omega⟩)]
  icases (ownSlice_slice _ _ s (DFrac.own 1) bs hb).1 $$ Hs with ⟨Hpre, Hmid, Hpost⟩
  wp_auto
  wp_apply wp_slice_make2 (V := w8) (intAt bs (uint.nat off)) as %b ⟨Hb, Hcap⟩
  · ipureintro; word
  wp_apply wp_slice_copy $$ [$Hb $Hmid] as %n ⟨-, Hb, Hmid⟩
  have hL : sint.nat (intAt bs (uint.nat off)) = uint.nat (intAt bs (uint.nat off)) := by word
  have hsub : subslice (sint.nat (off + W64 8)) (sint.nat (off + W64 8 + intAt bs (uint.nat off))) bs =
      bytesAt bs (uint.nat off) := by
    rw [hlo, hhi, hoff8n, bytesAt]
  have hsublen : (bytesAt bs (uint.nat off)).length = sint.nat (intAt bs (uint.nat off)) := by
    rw [hL, bytesAt]; simp only [subslice, List.length_drop, List.length_take]
    simp only [uint.nat, uint.Z] at Hoff ⊢; omega
  rw [hsub]
  have hc : (bytesAt bs (uint.nat off)).take
        (List.replicate (sint.nat (intAt bs (uint.nat off))) (_root_.Perennial.zero_val w8)).length ++
      (List.replicate (sint.nat (intAt bs (uint.nat off))) (_root_.Perennial.zero_val w8)).drop
        (bytesAt bs (uint.nat off)).length = bytesAt bs (uint.nat off) := by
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
