/-
`github.com/iasakura/verified-simple-db/simpledb/tx.NewTransactionMgr`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery
open github_com.iasakura.verified_simple_db.simpledb.tx

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx

/-- `NewTransactionMgr(fm, lm, bm)`, after a start of the program: it runs `Recover`, and from then on
transactions can use the files of `db.sizes` and their blocks. `db.blocks` is what the disk held of the
blocks at the start, `log` are the records of the log, and `recs` those after its last checkpoint.
`start` records what `Recover` has left, for `recovery_crash`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr.spec : Prop :=
  ∀ (fm lm bm : Loc) (γ : BufferNames) (dir logfile : GoString) (log : List Record)
    (recs : List LogRecord) (db : Database),
    Crashed log recs db.blocks →
    db.Wf →
    (∀ f n, db.sizes !! f = some n → n < 2 ^ 64) →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗ isLogMgr lm γ.log dir logfile ∗
        isBufferMgr bm γ dir logfile ∗ ownLog γ.log log ∗ isLSN γ.log (W64 0) log ∗
        ([∗map] blk ↦ c ∈ db.blocks, ownBlock γ blk 1 [.initial c] ∗ isFlushed γ blk [.initial c]) ∗
        [∗map] f ↦ n ∈ db.sizes, ownSize γ f 1 n }}
      (App (App (App (Val (@! NewTransactionMgr)) (Val #fm)) (Val #lm)) (Val #bm))
    {{ (tm : Loc) (γt : TxNames) (start : Start), RET #tm; ⌜γt.recovery.buffer = γ⌝ ∗
        isTransactionMgr tm γt ∗ isStart γt.recovery start ∗
        ⌜∀ blk, start.blocks !! blk = (db.blocks !! blk).map (recoverBlock recs blk)⌝ ∗
        ownDatabase γt ⟨start.blocks, db.sizes⟩ ∗
        ([∗map] blk ↦ _c ∈ db.blocks, isDatabaseBlock γt blk) ∗
        [∗map] f ↦ _n ∈ db.sizes, isDatabaseFile γt f }}

end spec

end Perennial
