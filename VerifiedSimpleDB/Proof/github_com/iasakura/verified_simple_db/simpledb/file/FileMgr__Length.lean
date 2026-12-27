/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Length`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Length
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__path
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.disk.Size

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.wp_proof
    (wp_path : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec (GF := GF) (hG := hG))
    (wp_diskSize : github_com.iasakura.verified_simple_db.simpledb.disk.Size.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.spec (GF := GF) (hG := hG) := by
  intro fm dir filename
  iintro %Φ ⟨#Hpkg, #Hfm⟩ HAU
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_path $$ [$Hfm]
  wp_apply wp_diskSize
  imod HAU with ⟨%q, %bs, Hf, Hclose⟩
  imodintro
  iexists q, bs
  iframe Hf
  iintro %n ⟨%Hn, Hf⟩
  imod Hclose $$ [$Hf] with HΦ
  · ipureintro; exact Hn
  imodintro
  iintro -
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
