/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetBytes`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetBytes
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetInt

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.wp_proof
    (wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.spec (GF := GF) (hG := hG) := fun p bs off b xs dq Hoff => by
  wp_start as ⟨Hpage, Hb⟩
  ihave %Hblen := ownSlice_len _ _ _ $$ Hb
  obtain ⟨hxl, hbl0⟩ := Hblen
  wp_auto
  wp_apply wp_SetInt p bs off b.len (by omega) $$ [$Hpage] as Hpage
  obtain ⟨bs1, hbs1⟩ : ∃ bs1, bs1 = updateBytes bs (uint.nat off) (encodeInt b.len) := ⟨_, rfl⟩
  rw [← hbs1]
  iNamed Hpage
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  obtain ⟨hlen, hlen0⟩ := Hlen
  have hfit : uint.nat off + (encodeInt b.len).length + xs.length ≤ bs.length := by
    rw [encodeInt_length]; simp only [uint.Z, uint.nat] at Hoff ⊢; omega
  have hbs1len : bs1.length = bs.length := by
    rw [hbs1]; exact updateBytes_length _ _ _ (by omega)
  have hbl : (bs.length : Int) < 2 ^ 63 := by rw [← hbs1len, hlen]; word
  have hoff8 : uint.Z (off + W64 8) = uint.Z off + 8 := by word
  have hoff8n : uint.nat (off + W64 8) = uint.nat off + 8 := by
    simp only [uint.nat, uint.Z] at hoff8 ⊢; omega
  have hblen : uint.Z b.len = xs.length := by word
  obtain ⟨hb, hlo, hhi⟩ := slice_bounds s.len (off + W64 8) b.len bs1.length hlen hlen0
    (by rw [hoff8, hblen, hbs1len]; exact Hoff)
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb.1, hb.2.1, by omega⟩)]
  icases (ownSlice_slice _ _ s (DFrac.own 1) bs1 hb).1 $$ Hs with ⟨Hpre, Hmid, Hpost⟩
  wp_auto
  wp_apply wp_slice_copy $$ [$Hmid $Hb] as %n ⟨-, Hmid, Hb⟩
  have hblenn : uint.nat b.len = xs.length := by simp only [uint.nat, uint.Z] at hblen ⊢; omega
  have hfit1 : uint.nat off + 8 + xs.length ≤ bs1.length := by
    rw [hbs1len]; simp only [uint.Z, uint.nat] at Hoff ⊢; omega
  have hsublen : (subslice (sint.nat (off + W64 8)) (sint.nat (off + W64 8 + b.len)) bs1).length =
      xs.length := by
    rw [hlo, hhi]; simp only [subslice, List.length_drop, List.length_take]; omega
  have hc : xs.take (subslice (sint.nat (off + W64 8)) (sint.nat (off + W64 8 + b.len)) bs1).length ++
      (subslice (sint.nat (off + W64 8)) (sint.nat (off + W64 8 + b.len)) bs1).drop xs.length = xs := by
    rw [hsublen, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [hc]
  have hW : W64 (xs.length : Int) = b.len := by word
  have hfinal : updateBytes bs (uint.nat off) (encodeInt (W64 xs.length) ++ xs) =
      bs1.take (sint.nat (off + W64 8)) ++ xs ++ bs1.drop (sint.nat (off + W64 8 + b.len)) := by
    rw [hW, ← updateBytes_updateBytes bs (encodeInt b.len) xs (uint.nat off) hfit, ← hbs1,
      encodeInt_length, updateBytes, hlo, hhi, hoff8n, hblenn]
  iapply HΦ
  iframe Hb
  unfold ownPage
  iexists s
  iframe Hbuf
  rw [hfinal]
  iapply ownSlice_update s bs1 xs _ _ hb hlen (by rw [hhi, hlo]; omega)
  iframe

end proof

end Perennial
