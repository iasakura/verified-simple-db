/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.setModified`'s spec.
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

/-- `b.setModified(txnum, lsn)`, called with the mutex held. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.setModified.spec : Prop :=
  ∀ (b : Loc) (t0 lsn0 t lsn : w64),
    {{ isPkgInit (PROP := IProp GF) pkg ∗ b.[Buffer, go!"txnum"] ↦ t0 ∗ b.[Buffer, go!"lsn"] ↦ lsn0 }}
      (App (App (Val (b @!! go.GoType.PointerType Buffer.ty @!! go!"setModified")) (Val #t)) (Val #lsn))
    {{ RET #(); b.[Buffer, go!"txnum"] ↦ t ∗
        b.[Buffer, go!"lsn"] ↦ (if uint.nat lsn0 < uint.nat lsn then lsn else lsn0) }}

end spec

end Perennial
