/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.assignToBlock`'s spec.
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

/-- `b.assignToBlock(blk)`, called with the mutex held, for a buffer without pins and a block without
a buffer: the buffer is assigned to `blk`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.assignToBlock.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (bufs : List Loc) (σ : BufferMgrState) (i : Nat)
    (s : BufferState) (blk : BlockId), σ.Wf → σ.bufs[i]? = some s → s.pins = 0 →
    (∀ (j : Nat) t, σ.bufs[j]? = some t → t.blk ≠ some blk) →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownBufferMgr bm γ dir logfile bufs σ ∗ isBlock γ blk }}
      (App (Val (s.ptr @!! go.GoType.PointerType Buffer.ty @!! go!"assignToBlock")) (Val #blk))
    {{ (σ' : BufferMgrState) (s' : BufferState), RET #(); ownBufferMgr bm γ dir logfile bufs σ' ∗
        ⌜σ'.Wf ∧ σ'.bufs[i]? = some s' ∧ s'.ptr = s.ptr ∧ s'.blk = some blk ∧ s'.pins = 0⌝ }}

end spec

end Perennial
