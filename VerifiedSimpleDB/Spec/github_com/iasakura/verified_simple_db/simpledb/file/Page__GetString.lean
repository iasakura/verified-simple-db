/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).GetString`'s spec.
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

/-- `p.GetString(offset)`: the string whose bytes are the byte slice stored at `offset`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.spec : Prop :=
  ∀ (p : Loc) (bs : List w8) (off : w64),
  uint.Z off + 8 + uint.Z (intAt bs (uint.nat off)) ≤ bs.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p bs }}
      (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"GetString")) (Val #off))
    {{ RET #((bytesAt bs (uint.nat off) : GoString)); ownPage p bs }}

end spec

end Perennial
