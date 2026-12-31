/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.newBuffer`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPage

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer.wp_proof
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer.spec (GF := GF) (hG := hG) := fun mu fm lm γ dir logfile => by
  wp_start as ⟨#HisFm, #HisLm, #Hinv⟩
  iapply wp_fupd
  wp_auto
  wp_apply wp_BlockSize
  wp_apply wp_NewPage (W64 diskBlockSize) (by decide) as %p Hpage
  ihave %Hnull := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  ipersist mu
  ipersist fm
  ipersist lm
  ipersist contents
  imodintro
  iapply HΦ
  iframe #
  isplitr
  · ipureintro; exact Hnull
  unfold ownBufferMem isBuffer
  simp only [BufferState.empty, Option.isSome_none]
  iexists p, _
  rw [show uint.nat (W64 diskBlockSize) = diskBlockSize by decide]
  iframe assigned blk Hpage
  rw [show W64 ((0 : Nat) : Int) = (0 : w64) from rfl, show W64 0 = (0 : w64) from rfl]
  iframe pins txnum lsn
  isplitr
  · iexists fm, lm
    iframe #
  isplitr
  · ipureintro; exact fun _ h => absurd h (by simp)
  · ileft; ipureintro; trivial

end proof

end Perennial
