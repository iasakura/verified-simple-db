/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.NewPage`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPage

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.NewPage.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG) := fun size Hsize => by
  wp_start
  wp_auto
  wp_apply wp_slice_make2 (V := w8) size as %sl ⟨Hsl, -⟩
  · ipureintro; word
  iStructNamed «$r0»
  iapply HΦ
  unfold ownPage
  iexists sl
  have hn : sint.nat size = uint.nat size := by word
  rw [hn]
  iframe

end proof

end Perennial
