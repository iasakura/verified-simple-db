/-
`github.com/iasakura/verified-simple-db/simpledb/disk.Size`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.disk.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.disk.Assumptions]

/-- `Size(f)`: the number of blocks of the file `f`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.disk.Size.spec : Prop :=
  ∀ (f : GoString),
    <<{ ∀∀ (q : DFrac) (bs : List (List w8)), (f d↦{q} bs : IProp GF) }>>
      (App (Val (@! Size)) (Val #f)) @@ ∅
    <<{ ∃∃ n : w64, ⌜uint.nat n = bs.length ∧ bs.length ≤ diskMaxBlocks⌝ ∗ f d↦{q} bs }>>
    {{ RET #n; True }}

end spec

end Perennial
