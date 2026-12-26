/-
`github.com/iasakura/verified-simple-db/simpledb/disk.Read`'s spec.
-/
module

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

/-- `Read(f, blk)`: the contents of block `blk` of the file `f`, in a new slice. Logically
atomic: the file's points-to is needed at one step only, so it can come from an invariant. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.disk.Read.spec : Prop :=
  ⊢ ∀ (f : GoString) (blk : w64) (Φ : val → IProp GF),
    (|={⊤,∅}=> ∃ (q : DFrac) (bs : List (List w8)) (b : List w8), f d↦{q} bs ∗
        ⌜bs[uint.nat blk]? = some b⌝ ∗
        (⌜b.length = diskBlockSize⌝ -∗ f d↦{q} bs ={∅,⊤}=∗
          ∀ sl : GoSlice, sl ↦* b -∗ Φ #sl)) -∗
    WP (App (App (Val (@! Read)) (Val #f)) (Val #blk)) {{ Φ }}

end spec

end Perennial
