/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.NewBlockId`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.spec (GF := GF) (hG := hG) := by
  intro filename number
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
