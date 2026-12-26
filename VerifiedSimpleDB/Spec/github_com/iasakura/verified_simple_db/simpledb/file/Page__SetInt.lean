/-
`github.com/iasakura/verified-simple-db/simpledb/file.(*Page).SetInt`'s spec.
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

/-- `p.SetInt(offset, n)`: the 8 bytes at `offset` become the encoding of `n`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec : Prop :=
  ∀ (p : Loc) (bs : List w8) (off n : w64),
  uint.Z off + 8 ≤ bs.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p bs }}
      (App (App (Val (p @!! go.GoType.PointerType Page.ty @!! go!"SetInt")) (Val #off)) (Val #n))
    {{ RET #(); ownPage p (updateBytes bs (uint.nat off) (encodeInt n)) }}

end spec

end Perennial
