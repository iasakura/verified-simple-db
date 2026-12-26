/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetBytes`'s spec.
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

/-- `p.SetBytes(offset, b)`: the bytes from `offset` on become the length of `b`, then its
bytes, which must fit in the page. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.spec : Prop :=
  ∀ (p : Loc) (bs : List w8) (off : w64) (b : GoSlice) (xs : List w8) (dq : DFrac),
  uint.Z off + 8 + xs.length ≤ bs.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p bs ∗ b ↦*{dq} xs }}
      (App (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"SetBytes")) (Val #off)) (Val #b))
    {{ RET #();
        ownPage p (updateBytes bs (uint.nat off) (encodeInt (W64 xs.length) ++ xs)) ∗
        b ↦*{dq} xs }}

end spec

end Perennial
