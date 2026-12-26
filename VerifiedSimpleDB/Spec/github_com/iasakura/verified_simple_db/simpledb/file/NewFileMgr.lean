/-
`github.com/iasakura/verified-simple-db/simpledb/file.NewFileMgr`'s spec.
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

/-- `NewFileMgr(dir)`: a file manager of the directory `dir`. It takes the files of `dir`,
whose blocks `d` gives, and returns one half of each of them. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr.spec : Prop :=
  ∀ (dir : GoString) (d : DiskState),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ diskFiles gooseDiskGS 1 d (inDir dir) }}
      (App (Val (@! NewFileMgr)) (Val #dir))
    {{ (fm : Loc), RET #fm; isFileMgr fm dir ∗ diskFiles gooseDiskGS (Qp.half 1) d (inDir dir) }}

end spec

end Perennial
