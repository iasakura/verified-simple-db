/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.GetRange`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr intAt bytesAt rangeAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (LogNames Record isLogMgr isLSN)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer

/-- `b.GetRange(offset, length)`: a new slice holding a copy of the `length` bytes at `offset` of the
block `blk` that `b` is pinned to. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetRange.spec : Prop :=
  ∀ (b : Loc) (γ : BufferNames) (blk : BlockId) (off len : w64),
  uint.nat off + uint.nat len ≤ diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPin γ b blk }}
    <<{ ∀∀ (q : Qp) (vs : BlockHistory) (v : BlockVersion), ownBlock γ blk q (vs ++ [v]) }>>
      (App (App (Val (b @!! go.GoType.PointerType Buffer.ty @!! go!"GetRange")) (Val #off)) (Val #len)) @@ ∅
    <<{ ownBlock γ blk q (vs ++ [v]) }>>
    {{ (bs : GoSlice), RET #bs; ownPin γ b blk ∗
        bs ↦* rangeAt v.contents (uint.nat off) (uint.nat len) }}

end spec

end Perennial
