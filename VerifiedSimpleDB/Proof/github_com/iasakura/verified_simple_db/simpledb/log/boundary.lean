/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.boundary`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.boundary
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetInt

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.log.boundary.wp_proof
    (wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetInt.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.boundary.spec (GF := GF) (hG := hG) := fun p pg blocksize Hlen => by
  wp_start as Hpage
  wp_auto
  wp_apply wp_GetInt p pg (W64 0) (by word) $$ [$Hpage] as Hpage
  unfold boundaryOf
  wp_if_destruct
  · rw [ite_eq_left Hif]
    wp_end
  · rw [ite_eq_right Hif]
    wp_end

end proof

end Perennial
