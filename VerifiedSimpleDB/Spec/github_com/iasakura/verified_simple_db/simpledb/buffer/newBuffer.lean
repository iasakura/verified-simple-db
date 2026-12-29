/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.newBuffer`'s spec.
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

/-- `newBuffer(mu, fm, lm)`: a buffer without a block. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer.spec : Prop :=
  ∀ (mu fm lm : Loc) (γ : BufferNames) (dir logfile : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗ isLogMgr lm γ.log dir logfile ∗
        inv bufN (bufferDiskInv γ dir logfile) }}
      (App (App (App (Val (@! newBuffer)) (Val #mu)) (Val #fm)) (Val #lm))
    {{ (b : Loc), RET #b; b.[Buffer, go!"mu"] ↦□ mu ∗ ⌜b ≠ null⌝ ∗
        ownBufferMem γ dir logfile (.empty b) }}

end spec

end Perennial
