/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.Append`'s spec.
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
  (BlockId isFileMgr intAt bytesAt encodeInt updateBytes zeroBlock)
open github_com.iasakura.verified_simple_db.simpledb.log (LogNames Record isLogMgr isLSN)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer

/-- `bm.Append(f)`: a block of zeros is added at the end of the file `f`, which has `n` blocks, and its
identifier returned. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Append.spec : Prop :=
  ∀ (bm : Loc) (γ : BufferNames) (dir logfile f : GoString) (n : Nat),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isBufferMgr bm γ dir logfile ∗ ownSize γ f 1 n }}
      (App (Val (bm @!! go.GoType.PointerType BufferMgr.ty @!! go!"Append")) (Val #f))
    {{ (k : w64), RET #({ Filename' := f, Number' := k } : BlockId);
        ⌜uint.nat k = n ∧ n ≤ diskMaxBlocks⌝ ∗ ownSize γ f 1 (n + 1) ∗
        ownBlock γ { Filename' := f, Number' := k } 1 [.initial zeroBlock] ∗
        isFlushed γ { Filename' := f, Number' := k } [.initial zeroBlock] }}

end spec

end Perennial
