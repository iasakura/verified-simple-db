/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetString`'s spec.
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

/-- `p.SetString(offset, str)`: `SetBytes` of the bytes of `str`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.spec : Prop :=
  ∀ (p : Loc) (bs : List w8) (off : w64) (str : GoString),
  uint.Z off + 8 + str.length ≤ bs.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p bs }}
      (App (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"SetString")) (Val #off)) (Val #str))
    {{ RET #(); ownPage p (updateBytes bs (uint.nat off) (encodeInt (W64 str.length) ++ str)) }}

end spec

end Perennial
