/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).GetBytes`'s spec.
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

/-- `p.GetBytes(offset)`: a new slice holding a copy of the byte slice stored at `offset`
(its length, the integer at `offset`, then its bytes), which must fit in the page. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.spec : Prop :=
  ∀ (p : Loc) (bs : List w8) (off : w64),
  uint.Z off + 8 + uint.Z (intAt bs (uint.nat off)) ≤ bs.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p bs }}
      (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"GetBytes")) (Val #off))
    {{ (b : GoSlice), RET #b;
        ownPage p bs ∗ b ↦* bytesAt bs (uint.nat off) ∗ ownSliceCap w8 b (DFrac.own 1) }}

end spec

end Perennial
