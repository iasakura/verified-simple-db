/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).GetRange`'s spec.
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

/-- `p.GetRange(offset, length)`: a new slice holding a copy of the `length` bytes at `offset`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.spec : Prop :=
  ∀ (p : Loc) (bs : List w8) (off len : w64),
  uint.Z off + uint.Z len ≤ bs.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p bs }}
      (App (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"GetRange")) (Val #off)) (Val #len))
    {{ (b : GoSlice), RET #b;
        ownPage p bs ∗ b ↦* rangeAt bs (uint.nat off) (uint.nat len) ∗
        ownSliceCap w8 b (DFrac.own 1) }}

end spec

end Perennial
