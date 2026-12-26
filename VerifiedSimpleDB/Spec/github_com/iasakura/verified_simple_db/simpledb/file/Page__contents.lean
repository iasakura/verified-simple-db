/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).contents`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.file

/-- `p.contents()`: the page's slice. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.contents.spec : Prop :=
  ∀ (p : Loc) (s : GoSlice) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ p.[Page, go!"buf"] ↦{dq} s }}
      (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"contents")) (Val #()))
    {{ RET #s; p.[Page, go!"buf"] ↦{dq} s }}

end spec

end Perennial
