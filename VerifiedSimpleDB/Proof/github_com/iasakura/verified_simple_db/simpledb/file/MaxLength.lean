/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.MaxLength`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.MaxLength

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.spec (GF := GF) (hG := hG) := fun strlen => by
  wp_start
  wp_auto
  wp_end

end proof

end Perennial
