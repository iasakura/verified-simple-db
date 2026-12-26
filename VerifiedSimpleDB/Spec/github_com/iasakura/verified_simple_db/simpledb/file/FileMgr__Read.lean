/-
`github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Read`'s spec.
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

/-- `fm.Read(blk, p)`: the page `p` gets the contents of the block `blk`. Logically atomic: a
part of the file's points-to is needed at one step only. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.spec : Prop :=
  ⊢ ∀ (fm : Loc) (dir : GoString) (blk : BlockId) (p : Loc) (old : List w8)
      (Φ : val → IProp GF),
    isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗ ownPage p old ∗
      ⌜old.length = diskBlockSize⌝ -∗
    (|={⊤,∅}=> ∃ (q : DFrac) (bs : List (List w8)) (b : List w8),
        filePath dir blk.Filename' d↦{q} bs ∗ ⌜bs[uint.nat blk.Number']? = some b⌝ ∗
        (filePath dir blk.Filename' d↦{q} bs ={∅,⊤}=∗ (ownPage p b -∗ Φ #()))) -∗
    WP (App (App (Val (fm @!! go.GoType.PointerType FileMgr.ty @!! go!"Read")) (Val #blk))
      (Val #p)) {{ Φ }}

end spec

end Perennial
