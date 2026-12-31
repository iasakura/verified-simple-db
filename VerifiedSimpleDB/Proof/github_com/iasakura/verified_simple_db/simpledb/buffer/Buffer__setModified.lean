/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.setModified`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__setModified

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.setModified.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.setModified.spec (GF := GF) (hG := hG) := fun b t0 lsn0 t lsn => by
  wp_start as ⟨Htxnum, Hlsn⟩
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    iapply HΦ
    iframe Htxnum Hlsn
  · rw [ite_eq_right (by word)]
    iapply HΦ
    iframe Htxnum Hlsn

end proof

end Perennial
