/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.flush`'s spec.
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

/-- `b.flush()`, called with the mutex held: the buffer `s`, at `i` of the pool, is not modified any
more. `fl` are the writes to disk so far. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (bufs : List Loc) (σ : BufferMgrState) (i : Nat)
    (s : BufferState), σ.Wf → σ.bufs[i]? = some s →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownBufferMgr bm γ dir logfile bufs σ }}
      (App (Val (s.ptr @!! go.GoType.PointerType Buffer.ty @!! go!"flush")) (Val #()))
    {{ (fl : List FlushedBlock), RET #(); ownBufferMgr bm γ dir logfile bufs (σ.flush i s fl) ∗
        ⌜(σ.flush i s fl).Wf ∧ ∀ x ∈ σ.flushed, x ∈ fl⌝ }}

end spec

end Perennial
