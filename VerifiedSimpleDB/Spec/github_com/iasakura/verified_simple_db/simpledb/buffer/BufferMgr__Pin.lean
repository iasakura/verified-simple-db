/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.Pin`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (LogNames Record isLogMgr isLSN)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer

/-- `bm.Pin(blk)`: a pinned buffer of the block `blk`, or `false` if there is none for too long. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (blk : BlockId),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isBufferMgr bm γ dir logfile ∗ isBlock γ blk }}
      (App (Val (bm @!! go.GoType.PointerType BufferMgr.ty @!! go!"Pin")) (Val #blk))
    {{ (b : Loc) (ok : Bool), RET (PairV #b #ok); if ok then ownPin γ b blk else True }}

end spec

end Perennial
