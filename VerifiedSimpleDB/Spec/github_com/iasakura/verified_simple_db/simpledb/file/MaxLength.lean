/-
`github.com/iasakura/verified-simple-db/simpledb/file.MaxLength`'s spec.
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

/-- `MaxLength(strlen)`: `IntSize + strlen`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.spec : Prop :=
  ∀ (strlen : w64),
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! MaxLength)) (Val #strlen))
    {{ RET #(W64 8 + strlen); True }}

end spec

end Perennial
