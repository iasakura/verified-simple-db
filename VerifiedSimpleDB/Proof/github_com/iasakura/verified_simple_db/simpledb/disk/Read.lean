/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/disk.Read`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.disk.Read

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
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.disk.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.disk.Read.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.disk.Read.spec (GF := GF) (hG := hG) := by
  intro f blk
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  iintro %Φ HAU
  wp_func_call
  unfold Read.impl
  wp_pures
  wp_bind (ExternalOp _ _ _)
  iapply wp_DiskRead
  imod HAU with ⟨%q, %bs, %b, ⟨Hf, %Hb⟩, Hclose⟩
  imodintro
  iexists q, bs, b
  iframe Hf
  isplitr
  · ipureintro; exact Hb
  iintro %Hlen Hf
  imod Hclose $$ [$Hf] with HΦ
  · ipureintro; exact Hlen
  imodintro
  wp_apply wp_string_to_bytes b as %sl ⟨Hsl, -⟩
  iapply HΦ $$ Hsl

end proof

end Perennial
