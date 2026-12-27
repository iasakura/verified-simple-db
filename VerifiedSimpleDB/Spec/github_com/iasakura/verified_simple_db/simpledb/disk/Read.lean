/-
`github.com/iasakura/verified-simple-db/simpledb/disk.Read`'s spec.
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

/-- `Read(f, blk)`: the contents of block `blk` of the file `f`, in a new slice. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.disk.Read.spec : Prop :=
  ∀ (f : GoString) (blk : w64),
    <<{ ∀∀ (q : DFrac) (bs : List (List w8)) (b : List w8),
        (f d↦{q} bs : IProp GF) ∗ ⌜bs[uint.nat blk]? = some b⌝ }>>
      (App (App (Val (@! Read)) (Val #f)) (Val #blk)) @@ ∅
    <<{ ⌜b.length = diskBlockSize⌝ ∗ f d↦{q} bs }>>
    {{ (sl : GoSlice), RET #sl; sl ↦* b }}

end spec

end Perennial
