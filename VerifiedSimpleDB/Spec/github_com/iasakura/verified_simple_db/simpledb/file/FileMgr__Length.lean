/-
`github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Length`'s spec.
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

/-- `fm.Length(filename)`: the number of blocks of the file. Logically atomic: a part of the
file's points-to is needed at one step only. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.spec : Prop :=
  ⊢ ∀ (fm : Loc) (dir filename : GoString) (Φ : val → IProp GF),
    isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir -∗
    (|={⊤,∅}=> ∃ (q : DFrac) (bs : List (List w8)), filePath dir filename d↦{q} bs ∗
        (∀ n : w64, ⌜uint.nat n = bs.length⌝ -∗
          filePath dir filename d↦{q} bs ={∅,⊤}=∗ Φ #n)) -∗
    WP (App (Val (fm @!! go.GoType.PointerType FileMgr.ty @!! go!"Length")) (Val #filename))
      {{ Φ }}

end spec

end Perennial
