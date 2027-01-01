/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.newBufferList`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery
open github_com.iasakura.verified_simple_db.simpledb.tx

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList.spec (GF := GF) (hG := hG) := fun bm γ dir logfile => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as #Hbm
  wp_auto
  wp_apply (wp_map_make1 (K := BlockId) (V := Loc)) with %mb Hmb
  wp_apply (wp_map_make1 (K := BlockId) (V := w64)) with %mp Hmp
  iapply HΦ
  iStructNamed «$r0»
  unfold ownBufferList
  iexists bm, mb, mp, ∅, dir, logfile
  rw [GMap.fmap_empty]
  iframe bm buffers pins Hmb Hmp Hbm
  isplitl
  · iapply BigSepM.bigSepM_empty.2
    itrivial
  ipureintro
  exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩

end proof

end Perennial
