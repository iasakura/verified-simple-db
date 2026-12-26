/-
`github.com/iasakura/verified-simple-db/simpledb/file.NewPageFromBytes`'s spec.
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

/-- `NewPageFromBytes(b)`: a page backed by `b`, which it takes. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.NewPageFromBytes.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs }}
      (App (Val (@! NewPageFromBytes)) (Val #b))
    {{ (p : Loc), RET #p; ownPage p bs }}

end spec

end Perennial
