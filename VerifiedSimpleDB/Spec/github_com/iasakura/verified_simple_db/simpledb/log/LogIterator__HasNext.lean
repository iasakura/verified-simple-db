/-
`github.com/iasakura/verified-simple-db/simpledb/log.LogIterator.HasNext`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.log

/-- `it.HasNext()`: whether there are records left. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.spec : Prop :=
  ∀ (it : Loc) (rs : List (List w8)),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogIterator it rs }}
      (App (Val (it @!! go.GoType.PointerType LogIterator.ty @!! go!"HasNext")) (Val #()))
    {{ RET #(decide (rs ≠ [])); isLogIterator it rs }}

end spec

end Perennial
