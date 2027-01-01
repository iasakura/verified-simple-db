/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetRange`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetRange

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.SetRange.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.SetRange.spec (GF := GF) (hG := hG) := fun p bs off b xs dq Hoff => by
  wp_start as ⟨Hpage, Hb⟩
  ihave %Hblen := ownSlice_len _ _ _ $$ Hb
  obtain ⟨hxl, hbl0⟩ := Hblen
  iNamed Hpage
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  obtain ⟨hlen, hlen0⟩ := Hlen
  have hbl : (bs.length : Int) < 2 ^ 63 := by rw [hlen]; word
  have hblen : uint.Z b.len = xs.length := by word
  obtain ⟨hb, hlo, hhi⟩ := slice_bounds s.len off b.len bs.length hlen hlen0
    (by rw [hblen]; exact Hoff)
  have hblenn : uint.nat b.len = xs.length := by simp only [uint.nat, uint.Z] at hblen ⊢; omega
  have hfit : uint.nat off + xs.length ≤ bs.length := by
    simp only [uint.Z, uint.nat] at Hoff ⊢; omega
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb.1, hb.2.1, by omega⟩)]
  icases (ownSlice_slice _ _ s (DFrac.own 1) bs hb).1 $$ Hs with ⟨Hpre, Hmid, Hpost⟩
  wp_auto
  wp_apply wp_slice_copy $$ [$Hmid $Hb] as %n ⟨-, Hmid, Hb⟩
  have hsublen : (subslice (sint.nat off) (sint.nat (off + b.len)) bs).length = xs.length := by
    rw [hlo, hhi]; simp only [subslice, List.length_drop, List.length_take]; omega
  have hc : xs.take (subslice (sint.nat off) (sint.nat (off + b.len)) bs).length ++
      (subslice (sint.nat off) (sint.nat (off + b.len)) bs).drop xs.length = xs := by
    rw [hsublen, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [hc]
  have hfinal : updateBytes bs (uint.nat off) xs =
      bs.take (sint.nat off) ++ xs ++ bs.drop (sint.nat (off + b.len)) := by
    rw [updateBytes, hlo, hhi, hblenn]
  iapply HΦ
  iframe Hb
  unfold ownPage
  iexists s
  iframe Hbuf
  rw [hfinal]
  iapply ownSlice_update s bs xs _ _ hb hlen (by rw [hhi, hlo]; omega)
  iframe

end proof

end Perennial
