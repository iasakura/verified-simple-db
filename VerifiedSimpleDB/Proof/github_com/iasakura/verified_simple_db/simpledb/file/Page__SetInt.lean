/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetInt`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetInt
public import Perennial.Spec.encoding.binary.bigEndian__PutUint64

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.wp_proof
    (wp_bigEndian_PutUint64 : encoding.binary.bigEndian.PutUint64.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG) := fun p bs off n Hoff => by
  wp_start as Hpage
  iNamed Hpage
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := encoding.binary.isInit_access $$ Hbin
  icases Hinit with ⟨-, #Hbe, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  obtain ⟨hlen, hlen0⟩ := Hlen
  have hoff : uint.nat off + 8 ≤ bs.length := by simp only [uint.Z, uint.nat] at Hoff ⊢; omega
  obtain ⟨hb, hlo, hhi⟩ := slice_bounds s.len off (W64 8) bs.length hlen hlen0 (by word)
  rw [show uint.nat (W64 8) = 8 by word] at hhi
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hb.1, hb.2.1, by omega⟩)]
  icases (ownSlice_slice off (off + W64 8) s (DFrac.own 1) bs hb).1 $$ Hs with ⟨Hpre, Hmid, Hpost⟩
  have hmid : (subslice (sint.nat off) (sint.nat (off + W64 8)) bs).length = 8 := by
    rw [hlo, hhi]; simp only [subslice, List.length_drop, List.length_take]; omega
  rw [← List.append_nil (subslice (sint.nat off) (sint.nat (off + W64 8)) bs)]
  wp_auto
  wp_apply wp_bigEndian_PutUint64 _ _ _ [] n hmid $$ [$Hmid] as Hmid
  rw [List.append_nil, show (u64Le n).reverse = encodeInt n from rfl]
  iapply HΦ
  unfold ownPage
  iexists s
  iframe Hbuf
  have hupd : updateBytes bs (uint.nat off) (encodeInt n) =
      bs.take (sint.nat off) ++ encodeInt n ++ bs.drop (sint.nat (off + W64 8)) := by
    rw [hlo, hhi, updateBytes, encodeInt_length]
  rw [hupd]
  iapply ownSlice_update s bs (encodeInt n) off (off + W64 8) hb hlen
    (by rw [encodeInt_length, hhi, hlo]; omega)
  iframe

end proof

end Perennial
