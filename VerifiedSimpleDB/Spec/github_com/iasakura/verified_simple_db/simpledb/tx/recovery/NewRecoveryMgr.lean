/-
`github.com/iasakura/verified-simple-db/simpledb/tx/recovery.NewRecoveryMgr`'s spec.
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

/-- `NewRecoveryMgr(txnum, lm, bm)`: the recovery manager of the transaction `t`, which starts here. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr.spec : Prop :=
  ∀ (t : w64) (lm bm : Loc) (γ : RecoveryNames) (dir logfile : GoString), t ≠ W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isRecovery lm bm γ dir logfile ∗ unusedTx γ t }}
      (App (App (App (Val (@! NewRecoveryMgr)) (Val #t)) (Val #lm)) (Val #bm))
    {{ (rm : Loc), RET #rm; isRecoveryMgr rm γ t ∗ ownTx γ t ∅ }}

end spec

end Perennial
