/-
`github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.path`'s spec.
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

/-- `fm.path(filename)`: the disk's name of the file `filename`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec : Prop :=
  ∀ (fm : Loc) (dir filename : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir }}
      (App (Val (fm @!! go.GoType.PointerType FileMgr.ty @!! go!"path")) (Val #filename))
    {{ RET #(filePath dir filename); True }}

end spec

end Perennial
