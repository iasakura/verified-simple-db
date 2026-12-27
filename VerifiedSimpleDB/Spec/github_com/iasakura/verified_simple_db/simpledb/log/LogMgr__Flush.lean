/-
`github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.Flush`'s spec.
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

/-- `lm.Flush(lsn)`: when it returns, the records up to the one whose LSN is `lsn` are on
disk. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.spec : Prop :=
  ∀ (lm : Loc) (γ : LogNames) (dir logfile : GoString) (lsn : w64) (rs : List (List w8)),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgr lm γ dir logfile ∗ isLSN γ lsn rs }}
      (App (Val (lm @!! go.GoType.PointerType LogMgr.ty @!! go!"Flush")) (Val #lsn))
    {{ RET #(); isDurable γ rs }}

end spec

end Perennial
