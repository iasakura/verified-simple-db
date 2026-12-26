/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.BlockSize`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG) := by
  intro fm
  wp_start
  wp_auto
  have e : W64 4096 = W64 diskBlockSize := rfl
  rw [e]
  iapply HΦ
  itrivial

end proof

end Perennial
