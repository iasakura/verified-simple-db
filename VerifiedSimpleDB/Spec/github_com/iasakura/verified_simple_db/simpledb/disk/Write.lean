/-
`github.com/iasakura/verified-simple-db/simpledb/disk.Write`'s spec.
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

/-- `Write(f, blk, data)`: block `blk` of the file `f` becomes `data`, or `data` is added at
the end of the file if `blk` is its number of blocks. Logically atomic, as `Read`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.disk.Write.spec : Prop :=
  ⊢ ∀ (f : GoString) (blk : w64) (sl : GoSlice) (dq : DFrac) (data : List w8)
      (Φ : val → IProp GF),
    ⌜data.length = diskBlockSize⌝ -∗ sl ↦*{dq} data -∗
    (|={⊤,∅}=> ∃ bs : List (List w8), f d↦ bs ∗ ⌜uint.nat blk ≤ bs.length⌝ ∗
        (f d↦ (writeBlock bs (uint.nat blk) data) ={∅,⊤}=∗ (sl ↦*{dq} data -∗ Φ #()))) -∗
    WP (App (App (App (Val (@! Write)) (Val #f)) (Val #blk)) (Val #sl)) {{ Φ }}

end spec

end Perennial
