/-
`github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.flush`'s spec.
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

/-- `lm.flush()`, called with the mutex held: `logpage` is written to the last block, and all the
records are on disk. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.spec : Prop :=
  ∀ (lm : Loc) (γ : LogNames) (dir logfile : GoString) (fm lp : Loc) (s : LogState),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgrFields lm γ dir logfile fm lp ∗
        ownLogMgr lm γ dir logfile lp s ∗ ⌜s.Wf γ.start⌝ }}
      (App (Val (lm @!! go.GoType.PointerType LogMgr.ty @!! go!"flush")) (Val #()))
    {{ RET #(); ownLogMgr lm γ dir logfile lp { s with cb := s.pg } ∗ isDurable γ s.recs }}

end spec

end Perennial
