/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogIterator.moveToBlock`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__moveToBlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Read
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.boundary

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

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.wp_proof
    (wp_Read : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.spec (GF := GF) (hG := hG))
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_boundary : github_com.iasakura.verified_simple_db.simpledb.log.boundary.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.spec (GF := GF) (hG := hG) := by
  intro it fm dir blk0 blk pg0 pos0 Hpg0
  iintro %Φ ⟨#Hpkg, #HisFm, Hit⟩ HAU
  unfold ownLogIterator
  iNamed Hit
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Read $$ [$HisFm $Hpage]
  · ipureintro; exact Hpg0
  imod HAU with ⟨%q, %bs, %pg, Hf, Hclose⟩
  imodintro
  iexists q, bs, pg
  iframe Hf
  iintro Hf
  imod Hclose $$ Hf with HΦ
  imodintro
  iintro ⟨Hpage, %Hpg⟩
  wp_auto
  wp_apply wp_BlockSize
  wp_apply wp_boundary p pg (W64 diskBlockSize) (by rw [Hpg]; decide) $$ [$Hpage] as Hpage
  iapply HΦ
  isplitl
  · iexists p
    iframe
  · ipureintro; exact Hpg

end proof

end Perennial
