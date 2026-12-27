/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/disk.Write`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.disk.Write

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

theorem github_com.iasakura.verified_simple_db.simpledb.disk.Write.wp_proof :
    github_com.iasakura.verified_simple_db.simpledb.disk.Write.spec (GF := GF) (hG := hG) := by
  intro f blk sl dq data
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  iintro %Φ ⟨Hsl, %Hlen⟩ HAU
  wp_func_call
  unfold Write.impl
  wp_pures
  wp_apply wp_bytes_to_string sl data dq $$ Hsl as Hsl
  iapply wp_DiskWrite f blk data Hlen
  imod HAU with ⟨%bs, ⟨Hf, %Hle⟩, Hclose⟩
  imodintro
  iexists bs
  iframe Hf
  isplitr
  · ipureintro; exact Hle
  iintro Hf
  imod Hclose $$ Hf with HΦ
  imodintro
  iapply HΦ $$ Hsl

end proof

end Perennial
