/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.path`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__path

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec (GF := GF) (hG := hG) := by
  intro fm dir filename
  wp_start as #Hfm
  icases isFileMgr_open $$ Hfm with ⟨%γ, %mu, #Hmu, #Hdir, #Hlock⟩
  wp_auto
  have e : dir ++ [47#8] ++ filename = filePath dir filename := rfl
  rw [e]
  iapply HΦ
  itrivial

end proof

end Perennial
