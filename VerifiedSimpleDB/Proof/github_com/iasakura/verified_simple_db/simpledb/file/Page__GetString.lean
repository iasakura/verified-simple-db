/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.(*Page).GetString`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetBytes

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.wp_proof
    (wp_GetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.spec (GF := GF) (hG := hG) := fun p bs off Hoff => by
  wp_start as Hpage
  wp_auto
  wp_apply wp_GetBytes p bs off Hoff $$ [$Hpage] as %b ⟨Hpage, Hb, -⟩
  wp_apply wp_bytes_to_string b (bytesAt bs (uint.nat off)) _ $$ [$Hb] as Hb
  iapply HΦ
  iframe

end proof

end Perennial
