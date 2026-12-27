/-
`github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.Append`'s spec.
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

/-- `lm.Append(logrec)`: the record `r` in the slice `b` becomes the last record of the log. The
record must fit in a block with its length and the boundary. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.spec : Prop :=
  ∀ (lm : Loc) (γ : LogNames) (dir logfile : GoString) (b : GoSlice) (r : List w8)
      (dq : DFrac), r.length + 16 ≤ diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isLogMgr lm γ dir logfile ∗ b ↦*{dq} r }}
    <<{ ∀∀ recs : List (List w8), ownLog γ recs }>>
      (App (Val (lm @!! go.GoType.PointerType LogMgr.ty @!! go!"Append")) (Val #b)) @@ ∅
    <<{ ownLog γ (recs ++ [r]) }>>
    {{ (lsn : w64), RET #lsn; b ↦*{dq} r ∗ isLSN γ lsn (recs ++ [r]) }}

end spec

end Perennial
