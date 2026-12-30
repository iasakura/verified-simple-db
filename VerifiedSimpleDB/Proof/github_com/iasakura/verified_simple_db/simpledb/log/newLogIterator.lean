/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.newLogIterator`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPage
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__moveToBlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator.wp_proof
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG))
    (wp_moveToBlock : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator.spec (GF := GF) (hG := hG) := by
  intro fm dir blk
  iintro %Φ ⟨#Hpkg, #HisFm⟩ HAU
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_BlockSize
  wp_apply wp_NewPage (W64 diskBlockSize) (by decide) as %p Hpage
  iStructNamed «$r0»
  wp_apply wp_moveToBlock «$r0_ptr» fm dir _ blk
    (List.replicate (uint.nat (W64 diskBlockSize)) (W8 0)) _ List.length_replicate
    $$ [$HisFm fm blk p currentpos Hpage]
  · unfold ownLogIterator
    iexists p
    iframe
  imod HAU with ⟨%q, %bs, %pg, Hf, Hclose⟩
  imodintro
  iexists q, bs, pg
  iframe Hf
  iintro Hf
  imod Hclose $$ Hf with HΦ
  imodintro
  iintro Hit
  wp_auto
  iapply HΦ $$ Hit

end proof

end Perennial
