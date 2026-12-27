/-
`github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.Iterator`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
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

/-- `lm.Iterator()`: an iterator over the records of the log, which are on disk when it
returns. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.spec : Prop :=
  ∀ (lm : Loc) (γ : LogNames) (dir logfile : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgr lm γ dir logfile }}
    <<{ ∀∀ recs : List (List w8), ownLog γ recs }>>
      (App (Val (lm @!! go.GoType.PointerType LogMgr.ty @!! go!"Iterator")) (Val #())) @@ ∅
    <<{ ownLog γ recs }>>
    {{ (it : Loc), RET #it; isLogIterator it recs ∗ isDurable γ recs }}

end spec

end Perennial
