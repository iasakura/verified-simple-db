/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.NewConcurrencyMgr`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId intoValInj_blockId)
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr.spec (GF := GF) (hG := hG) := fun lt γ R => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as #Hlt
  wp_auto
  wp_apply (wp_map_make1 (K := BlockId) (V := Bool)) with %m Hm
  iapply HΦ
  iStructNamed «$r0»
  unfold ownConcurrencyMgr
  iexists lt, m
  rw [GMap.fmap_empty]
  iframe locktbl locks Hm Hlt
  iapply BigSepM.bigSepM_empty.2
  itrivial

end proof

end Perennial
