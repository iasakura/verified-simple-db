/-
`github.com/iasakura/verified-simple-db/simpledb/log.NewLogMgr`'s spec.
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

/-- `NewLogMgr(fm, logfile)`: a log manager of the file `logfile`, which holds the records
`recs`. It takes the part of the file that `fm` leaves to its callers. The LSN 0, which no new
record gets, stands for `recs`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr.spec : Prop :=
  ∀ (fm : Loc) (dir logfile : GoString) (bs : DiskFile) (recs : List Record), LogFile bs recs →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗ filePath dir logfile d↦{½} bs }}
      (App (App (Val (@! NewLogMgr)) (Val #fm)) (Val #logfile))
    {{ (lm : Loc) (γ : LogNames), RET #lm;
        isLogMgr lm γ dir logfile ∗ ownLog γ recs ∗ isDurable γ recs ∗ isLSN γ 0 recs }}

end spec

end Perennial
