/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.bufferList.getBuffer`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__getBuffer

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

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.getBuffer.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.getBuffer.spec (GF := GF) (hG := hG) := fun bl γ pins blk hblk => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start as Hbl
  unfold ownBufferList
  icases Hbl with ⟨%bm, %mb, %mp, %buffers, %dir, %logfile, Hbl⟩
  iNamedSuffix Hbl "_l"
  wp_auto
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((Hdom_l blk).trans hblk)
  wp_apply wp_map_lookup1 $$ Hbuffers_l with Hbuffers_l
  rw [hb, Option.getD_some]
  icases BigSepM.bigSepM_lookup_acc hb $$ Hown_l with ⟨Hb, Hown_l⟩
  iapply HΦ
  iframe Hb
  iintro Hb
  iexists bm, mb, mp, buffers, dir, logfile
  iframe bm_l buffers_l pins_l Hbuffers_l Hpins_l HisBm_l
  isplitl
  · iapply Hown_l $$ Hb
  ipureintro
  exact ⟨Hdom_l, Hcount_l⟩

end proof

end Perennial
