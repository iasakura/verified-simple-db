/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.SetString`'s spec.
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
  (BlockId isFileMgr intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (LogNames Record isLogMgr isLSN)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer

/-- `b.SetString(offset, str, txnum, lsn)`: `SetInt` for the string `str`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetString.spec : Prop :=
  ∀ (b : Loc) (γ : BufferNames) (blk : BlockId) (off t lsn : w64) (str : GoString)
    (rs : List Record), uint.nat off + 8 + str.length ≤ diskBlockSize → t ≠ W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPin γ b blk ∗ isLSN γ.log lsn rs }}
    <<{ ∀∀ (vs : BlockHistory) (v : BlockVersion), ownBlock γ blk 1 (vs ++ [v]) }>>
      (App (App (App (App (Val (b @!! go.GoType.PointerType Buffer.ty @!! go!"SetString")) (Val #off)) (Val #str)) (Val #t)) (Val #lsn)) @@ ↑bufN
    <<{ ownBlock γ blk 1 (vs ++ [v] ++
        [⟨updateBytes v.contents (uint.nat off) (encodeInt (W64 str.length) ++ str), t, rs⟩]) }>>
    {{ RET #(); ownPin γ b blk }}

end spec

end Perennial
