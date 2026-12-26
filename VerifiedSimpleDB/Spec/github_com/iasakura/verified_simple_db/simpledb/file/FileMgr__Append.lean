/-
`github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Append`'s spec.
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

/-- `fm.Append(filename)`: a block of zeros is added at the end of the file, and its
identifier returned. Logically atomic, although it reads the length and writes the block in
two steps: the caller's half of the file is needed at the second only. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.spec : Prop :=
  ⊢ ∀ (fm : Loc) (dir filename : GoString) (Φ : val → IProp GF),
    isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir -∗
    (|={⊤,∅}=> ∃ bs : List (List w8), filePath dir filename d↦{½} bs ∗
        (∀ n : w64, ⌜uint.nat n = bs.length⌝ -∗
          filePath dir filename d↦{½} (bs ++ [zeroBlock]) ={∅,⊤}=∗
            Φ #({ Filename' := filename, Number' := n } : BlockId))) -∗
    WP (App (Val (fm @!! go.GoType.PointerType FileMgr.ty @!! go!"Append")) (Val #filename))
      {{ Φ }}

end spec

end Perennial
