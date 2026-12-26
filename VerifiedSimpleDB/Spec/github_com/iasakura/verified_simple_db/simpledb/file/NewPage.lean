/-
`github.com/iasakura/verified-simple-db/simpledb/file.NewPage`'s spec.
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

/-- `NewPage(size)`: a page of `size` zero bytes. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec : Prop :=
  ∀ (size : w64), uint.Z size < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (Val (@! NewPage)) (Val #size))
    {{ (p : Loc), RET #p; ownPage p (List.replicate (uint.nat size) (W8 0)) }}

end spec

end Perennial
