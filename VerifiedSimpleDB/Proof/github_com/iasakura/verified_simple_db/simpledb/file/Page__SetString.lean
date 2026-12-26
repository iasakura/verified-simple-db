/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetString`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetBytes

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.wp_proof
    (wp_SetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.spec (GF := GF) (hG := hG) := fun p bs off str Hoff => by
  wp_start as Hpage
  wp_auto
  wp_apply wp_string_to_bytes str as %b ⟨Hb, -⟩
  wp_apply wp_SetBytes p bs off b str (DFrac.own 1) Hoff $$ [$Hpage $Hb] as ⟨Hpage, -⟩
  iapply HΦ
  iframe

end proof

end Perennial
