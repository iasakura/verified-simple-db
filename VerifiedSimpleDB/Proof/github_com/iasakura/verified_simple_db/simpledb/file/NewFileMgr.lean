/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.NewFileMgr`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr.spec (GF := GF) (hG := hG) := by
  intro dir d
  wp_start as Hfiles
  iapply wp_fupd
  wp_auto
  icases (diskFiles_halves _ d _).1 $$ Hfiles with ⟨Hlock, Hfiles⟩
  imod sync.init_Mutex (fileMgrInv dir) ⊤ «$v0_ptr» $$ «$v0» [Hlock] with ⟨%γ, #Hmutex⟩
  · inext; unfold fileMgrInv; iexists d; iexact Hlock
  iStructNamed «$r0»
  ipersist mu
  ipersist dir
  imodintro
  iapply HΦ
  iframe Hfiles
  unfold isFileMgr
  iexists γ, «$v0_ptr»
  iframe #

end proof

end Perennial
