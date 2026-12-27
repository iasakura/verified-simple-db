/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/disk.Size`.
-/
module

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
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.disk.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.disk.Size.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.disk.Size.spec (GF := GF) (hG := hG) := by
  intro f
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  iintro %Φ HAU
  wp_func_call
  unfold Size.impl
  wp_pures
  iapply wp_DiskSize
  imod HAU with ⟨%q, %bs, Hf, Hclose⟩
  imodintro
  iexists q, bs
  iframe Hf
  iintro %n %Hn Hf
  imod Hclose $$ [$Hf] with HΦ
  · ipureintro; exact Hn
  imodintro
  iapply HΦ
  itrivial

end proof

end Perennial
