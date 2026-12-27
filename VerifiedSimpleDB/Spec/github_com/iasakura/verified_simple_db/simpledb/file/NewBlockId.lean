/-
`github.com/iasakura/verified-simple-db/simpledb/file.NewBlockId`'s spec.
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

/-- `NewBlockId(filename, number)`: the identifier of block `number` of the file `filename`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.spec : Prop :=
  ∀ (filename : GoString) (number : w64),
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (App (Val (@! NewBlockId)) (Val #filename)) (Val #number))
    {{ RET #({ Filename' := filename, Number' := number } : BlockId); True }}

end spec

end Perennial
