/-
`github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Write`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgrBase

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
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.file

/-- `fm.Write(blk, p)`: the block `blk` gets the contents `b` of the page `p`; if `blk` is the
number of blocks of the file, the block is added at its end. Logically atomic: the caller's
half of the file is needed at the step at which the disk changes only. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.spec : Prop :=
  ⊢ ∀ (fm : Loc) (dir : GoString) (blk : BlockId) (p : Loc) (b : List w8)
      (Φ : val → IProp GF),
    isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗ ownPage p b ∗
      ⌜b.length = diskBlockSize⌝ -∗
    (|={⊤,∅}=> ∃ bs : List (List w8),
        filePath dir blk.Filename' d↦{½} bs ∗ ⌜uint.nat blk.Number' ≤ bs.length⌝ ∗
        (filePath dir blk.Filename' d↦{½} (writeBlock bs (uint.nat blk.Number') b) ={∅,⊤}=∗
          (ownPage p b -∗ Φ #()))) -∗
    WP (App (App (Val (fm @!! go.GoType.PointerType FileMgr.ty @!! go!"Write")) (Val #blk))
      (Val #p)) {{ Φ }}

end spec

end Perennial
