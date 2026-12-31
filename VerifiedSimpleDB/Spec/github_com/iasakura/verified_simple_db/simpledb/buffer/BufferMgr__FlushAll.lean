/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.FlushAll`'s spec.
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

/-- `bm.FlushAll(txnum)`: the blocks that the transaction `t` changed last are on disk. `mods` are
those that the caller asks about. Its fractions keep other threads from changing them. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (t : w64) (q : Qp)
    (mods : List (BlockId × BlockHistory)),
    (∀ m ∈ mods, ∃ vs v, m.2 = vs ++ [v] ∧ v.tx = t) →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isBufferMgr bm γ dir logfile ∗
        [∗list] m ∈ mods, ownBlock γ m.1 q m.2 }}
      (App (Val (bm @!! go.GoType.PointerType BufferMgr.ty @!! go!"FlushAll")) (Val #t))
    {{ RET #(); [∗list] m ∈ mods, ownBlock γ m.1 q m.2 ∗ isFlushed γ m.1 m.2 }}

end spec

end Perennial
