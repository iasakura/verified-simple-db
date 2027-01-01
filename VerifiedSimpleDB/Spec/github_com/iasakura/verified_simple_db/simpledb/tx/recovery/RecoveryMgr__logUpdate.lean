/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.RecoveryMgr.logUpdate`'s spec.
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

/-- `rm.logUpdate(b, blk, offset, length)`: the log has the record of a change of the `len` bytes at `off`
of the block `blk`, which holds `c`. The block does not have the change yet. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.logUpdate.spec : Prop :=
  ∀ (rm : Loc) (γ : RecoveryNames) (t : w64) (old : GMap BlockId DiskBlock) (b : Loc) (blk : BlockId)
    (off len : w64) (w : Option w64) (c : DiskBlock),
  w = none ∨ w = some t → uint.nat off + uint.nat len ≤ diskBlockSize →
  blk.Filename'.length + uint.nat len + 64 ≤ diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isRecoveryMgr rm γ t ∗ ownTx γ t old ∗
        ownPin γ.buffer b blk ∗ ownContents γ blk 1 w c }}
      (App (App (App (App (Val (rm @!! go.GoType.PointerType RecoveryMgr.ty @!! go!"logUpdate")) (Val #b)) (Val #blk)) (Val #off)) (Val #len))
    {{ (lsn : w64) (l : List Record), RET #lsn; isLSN γ.buffer.log lsn l ∗
        ownPending γ t (old ∪ {[blk := c]}) ⟨blk, off, rangeAt c (uint.nat off) (uint.nat len)⟩ l ∗
        ownPin γ.buffer b blk ∗ ownContents γ blk 1 (some t) c }}

end spec

end Perennial
