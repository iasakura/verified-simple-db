/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.SetInt`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.recovery

/-- `rm.SetInt(b, blk, offset, n)`: the transaction `t` writes the integer `n` at `off` of the block `blk`,
which `b` is pinned to. No other transaction that has not ended has changed the block. The record of
the change, which has the name of the file, must fit in a block of the log. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetInt.spec : Prop :=
  ∀ (rm : Loc) (γ : RecoveryNames) (t : w64) (old : GMap BlockId DiskBlock) (b : Loc) (blk : BlockId)
    (off n : w64) (w : Option w64) (c : DiskBlock),
  w = none ∨ w = some t → uint.nat off + 8 ≤ diskBlockSize →
  blk.Filename'.length + 72 ≤ diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isRecoveryMgr rm γ t ∗ ownTx γ t old ∗
        ownPin γ.buffer b blk ∗ ownContents γ blk 1 w c }}
      (App (App (App (App (Val (rm @!! go.GoType.PointerType RecoveryMgr.ty @!! go!"SetInt")) (Val #b)) (Val #blk)) (Val #off)) (Val #n))
    {{ RET #(); ownTx γ t (old ∪ {[blk := c]}) ∗ ownPin γ.buffer b blk ∗
        ownContents γ blk 1 (some t) (updateBytes c (uint.nat off) (encodeInt n)) }}

end spec

end Perennial
