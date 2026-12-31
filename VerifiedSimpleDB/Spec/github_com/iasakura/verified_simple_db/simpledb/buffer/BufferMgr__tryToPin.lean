/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.tryToPin`'s spec.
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

/-- `bm.tryToPin(blk)`, called with the mutex held: a buffer with one more pin, or `nil`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.tryToPin.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (bufs : List Loc) (σ : BufferMgrState) (blk : BlockId),
    σ.Wf →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isBufferPool bm bufs ∗ ownBufferMgr bm γ dir logfile bufs σ ∗
        isBlock γ blk }}
      (App (Val (bm @!! go.GoType.PointerType BufferMgr.ty @!! go!"tryToPin")) (Val #blk))
    {{ (b : Loc) (σ' : BufferMgrState), RET #b; ownBufferMgr bm γ dir logfile bufs σ' ∗ ⌜σ'.Wf⌝ ∗
        (⌜b = null⌝ ∨ ⌜b ∈ bufs ∧ b ≠ null⌝ ∗ ghostMapElem γ.pins b (.own pinFrac) (some blk)) }}

end spec

end Perennial
