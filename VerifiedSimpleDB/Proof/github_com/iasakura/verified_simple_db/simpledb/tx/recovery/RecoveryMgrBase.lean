/-
The ghost state and the invariant of the recovery manager.

What its clients see (`γ : RecoveryNames` names the ghost state since one call of `Recover`):

* `isRecovery lm bm γ dir logfile` (persistent): `Recover` has run with the log manager `lm` and the
  buffer manager `bm`, and since then the blocks are changed by recovery managers only;
* `ownNumbers γ n`: the transaction numbers from `n` on are not in use. It gives `unusedTx γ t`, the
  right to start the transaction `t`, for one number after the other;
* `isRecoveryMgr rm γ t` (persistent): `rm` is the recovery manager of the transaction `t`;
* `ownTx γ t old`: the transaction `t` has not ended. It has changed the blocks of `old`, which are
  there with their contents before its first change;
* `ownContents γ blk q w c`: the block `blk` holds `c`. `w` is the transaction that has changed it
  and has not ended, if there is one. Like a points-to, a fraction `q` is enough to read the block,
  and `1` is needed to change it;
* `isCommitted γ t new` (persistent): the commit record of the transaction `t` is on disk. At its
  commit, the blocks that it has changed held `new`.

Who owns what.

* The invariant `recoveryInv` holds the log (`ownLog`), one half of the versions of each block
  (`ownBlock γ.buffer blk (1/2)`), and the state of all transactions. It says that the state is
  well-formed (`RecoveryState.Wf`): among other things, `Recover` would give every block the
  contents that the committed transactions have left, if the program crashed now.
* The transaction that has the xlock on a block has `ownContents γ blk 1 w c`, with the other half of
  its versions.
-/
module

public import Perennial.Proof.ProofPrelude
public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Encoding
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryState

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.tx.recovery

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer

/-! ## Countable types, for the ghost state -/

section countable
variable [GooseExts]

instance : Pos.Countable Update :=
  .ofInjective (fun u => Pos.Countable.encode (u.blk, u.offset, u.old)) fun a b h => by
    have h := Pos.encode_inj h
    simp only [Prod.mk.injEq] at h
    exact Update.ext h.1 h.2.1 h.2.2

instance : Pos.Countable TxState :=
  .ofInjective (fun s => Pos.Countable.encode
    (A := (GMap BlockId DiskBlock × List Update × Option Update) ⊕ Option (GMap BlockId DiskBlock))
    (match s with
      | .active old us p => .inl (old, us, p)
      | .committed new => .inr (some new)
      | .rolledBack => .inr none)) fun a b h => by
    have h := Pos.encode_inj h
    cases a <;> cases b <;> simp_all

instance : Pos.Countable Start :=
  .ofInjective (fun s => Pos.Countable.encode (s.log, s.blocks)) fun a b h => by
    have h := Pos.encode_inj h
    cases a; cases b; simp_all

end countable

/-- The ghost names of the recovery manager. -/
structure RecoveryNames where
  /-- The names of the buffer manager, with those of the log manager. -/
  buffer : BufferNames
  /-- The state of each transaction (`GMap w64 TxState`). -/
  txs : GName
  /-- The transaction that has changed the block and has not ended, for each block
  (`GMap BlockId (Option w64)`). -/
  writers : GName
  /-- The transaction numbers that were given out (`GMap w64 Unit`). -/
  numbers : GName
  /-- What `Recover` has left (`Start`). It does not change. -/
  start : GName

def recN : Namespace := nroot .@ "simpledb.recovery"

/-- The next `Recover` can read the log: it ends with a checkpoint record, when `Recover` returns, and
each record that was appended since is one that fits in a block. The blocks are still the ones that
`Recover` has left. -/
structure RecoveryState.Readable [GooseExts] (σ : RecoveryState) (start : Start) : Prop where
  checkpoint : ∃ pre, start.log = pre ++ [LogRecord.checkpoint.encode]
  fits : ∀ r ∈ σ.records, r.Fits
  blocks : ∀ blk, (σ.blocks !! blk).isSome = (start.blocks !! blk).isSome

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.recovery :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.recovery :=
  build_get_is_pkg_init_wf

/-- No transaction has had the number `t` since `Recover`. -/
def unusedTx (γ : RecoveryNames) (t : w64) : IProp GF := ghostMapElem γ.numbers t (.own 1) ()

/-- No transaction has had a number from `n` on since `Recover`. -/
def ownNumbers (γ : RecoveryNames) (n : Nat) : IProp GF :=
  iprop(∃ used : GMap w64 Unit, ghostMapAuth γ.numbers 1 used ∗
    ⌜∀ t, (used !! t).isSome → uint.nat t < n⌝)

/-- The transaction `t` has not ended. `old` are the blocks that it has changed, with their contents
before its first change. -/
def ownTx (γ : RecoveryNames) (t : w64) (old : GMap BlockId DiskBlock) : IProp GF :=
  iprop(∃ us : List Update, ghostMapElem γ.txs t (.own 1) (TxState.active old us none))

/-- The block `blk` holds `c`. `w` is the transaction that has changed it and has not ended. -/
def ownContents (γ : RecoveryNames) (blk : BlockId) (q : Qp) (w : Option w64) (c : DiskBlock) :
    IProp GF :=
  iprop(∃ (vs : BlockHistory) (v : BlockVersion), ownBlock γ.buffer blk q.half (vs ++ [v]) ∗
    ⌜v.contents = c⌝ ∗ ghostMapElem γ.writers blk (.own q) w)

/-- `start` is what `Recover` has left. -/
def isStart (γ : RecoveryNames) (start : Start) : IProp GF := dghostVar γ.start .discard start

/-- The commit record of the transaction `t` is on disk. At its commit, the blocks that it has
changed held `new`. -/
def isCommitted (γ : RecoveryNames) (t : w64) (new : GMap BlockId DiskBlock) : IProp GF :=
  iprop(∃ (start : Start) (rs : List LogRecord), isStart γ start ∗
    isDurable γ.buffer.log (start.logWith (rs ++ [.commit t])) ∗
    ghostMapElem γ.txs t .discard (TxState.committed new))

/-- `v` is the log record `r` in memory, as `readLogRecord` returns it. -/
def ownLogRecord (v : logRecord) (r : LogRecord) : IProp GF :=
  iprop(⌜v.op' = r.op ∧ v.txnum' = r.txnum.getD (W64 0)⌝ ∗ match r with
    | .update _ u => iprop(⌜v.blk' = u.blk ∧ v.offset' = u.offset⌝ ∗ v.old' ↦* u.old)
    | _ => iprop(True))

/-- The ownership that goes with the state `σ` of the recovery manager. -/
def ownRecovery (γ : RecoveryNames) (σ : RecoveryState) (start : Start) : IProp GF :=
  iprop("#Hstart" ∷ isStart γ start ∗
    "#Hdurable" ∷ isDurable γ.buffer.log start.log ∗
    "Hlog" ∷ ownLog γ.buffer.log (start.logWith σ.records) ∗
    "Htxs" ∷ ghostMapAuth γ.txs 1 σ.txs ∗
    "Hwriters" ∷ ghostMapAuth γ.writers 1 (GMap.fmap (·.writer) σ.blocks) ∗
    "Hversions" ∷ ([∗map] blk ↦ h ∈ GMap.fmap (·.versions) σ.blocks,
      ownBlock γ.buffer blk (Qp.half 1) h) ∗
    "#Hflushed" ∷ ([∗map] blk ↦ h ∈ GMap.fmap (·.flushed) σ.blocks, isFlushed γ.buffer blk h) ∗
    "Hnumbers" ∷ ([∗map] t ↦ _s ∈ σ.txs, unusedTx γ t))

/-- What holds at every step of the program after `Recover`. -/
def recoveryInv (γ : RecoveryNames) : IProp GF :=
  iprop(∃ (σ : RecoveryState) (start : Start), ⌜σ.Wf start ∧ σ.Readable start⌝ ∗
    ownRecovery γ σ start)

instance (γ : RecoveryNames) (start : Start) : Persistent (isStart (GF := GF) γ start) := by
  unfold isStart; infer_instance
instance (γ : RecoveryNames) (start : Start) : Timeless (isStart (GF := GF) γ start) := by
  unfold isStart; infer_instance

/-- `γ` has one `start`. So the `start` of `recovery_crash` is the one that `Recover` has returned. -/
theorem isStart_agree {γ : RecoveryNames} {start start' : Start} :
    ⊢ isStart (GF := GF) γ start -∗ isStart γ start' -∗ ⌜start = start'⌝ := by
  unfold isStart
  exact dghostVar_agree _ _ _ _ _

instance (γ : RecoveryNames) (t : w64) : Timeless (unusedTx (GF := GF) γ t) := by
  unfold unusedTx; infer_instance
instance (γ : RecoveryNames) (n : Nat) : Timeless (ownNumbers (GF := GF) γ n) := by
  unfold ownNumbers; infer_instance
instance (γ : RecoveryNames) (t : w64) (old : GMap BlockId DiskBlock) :
    Timeless (ownTx (GF := GF) γ t old) := by unfold ownTx; infer_instance
instance (γ : RecoveryNames) (blk : BlockId) (q : Qp) (w : Option w64) (c : DiskBlock) :
    Timeless (ownContents (GF := GF) γ blk q w c) := by unfold ownContents; infer_instance
instance (γ : RecoveryNames) (t : w64) (new : GMap BlockId DiskBlock) :
    Persistent (isCommitted (GF := GF) γ t new) := by unfold isCommitted; infer_instance
instance (γ : BufferNames) (blk : BlockId) (h : BlockHistory) :
    Timeless (isFlushed (GF := GF) γ blk h) := by unfold isFlushed; infer_instance
instance (γ : RecoveryNames) (σ : RecoveryState) (start : Start) :
    Timeless (ownRecovery (GF := GF) γ σ start) := by
  unfold ownRecovery; infer_instance
instance (γ : RecoveryNames) : Timeless (recoveryInv (GF := GF) γ) := by
  unfold recoveryInv; infer_instance

/-- `Recover` has run with the log manager `lm` and the buffer manager `bm`. -/
def isRecovery (lm bm : Loc) (γ : RecoveryNames) (dir logfile : GoString) : IProp GF :=
  iprop(∃ rs : List Record, "#HisLm" ∷ isLogMgr lm γ.buffer.log dir logfile ∗
    "#HisBm" ∷ isBufferMgr bm γ.buffer dir logfile ∗
    "#Hinv" ∷ inv recN (recoveryInv γ) ∗
    "#Hzero" ∷ isLSN γ.buffer.log (W64 0) rs)

instance (lm bm : Loc) (γ : RecoveryNames) (dir logfile : GoString) :
    Persistent (isRecovery (GF := GF) lm bm γ dir logfile) := by unfold isRecovery; infer_instance

/-- `rm` is the recovery manager of the transaction `t`. -/
def isRecoveryMgr (rm : Loc) (γ : RecoveryNames) (t : w64) : IProp GF :=
  iprop(∃ (lm bm : Loc) (dir logfile : GoString),
    "#lm" ∷ rm.[RecoveryMgr, go!"lm"] ↦□ lm ∗
    "#bm" ∷ rm.[RecoveryMgr, go!"bm"] ↦□ bm ∗
    "#txnum" ∷ rm.[RecoveryMgr, go!"txnum"] ↦□ t ∗
    "%Ht0" ∷ ⌜t ≠ W64 0⌝ ∗
    "#Hrec" ∷ isRecovery lm bm γ dir logfile)

instance (rm : Loc) (γ : RecoveryNames) (t : w64) :
    Persistent (isRecoveryMgr (GF := GF) rm γ t) := by unfold isRecoveryMgr; infer_instance

/-- The transaction `t` has appended the record of its change `u` to the log, which held the records
`l` then. Its block does not have the change yet. -/
def ownPending (γ : RecoveryNames) (t : w64) (old : GMap BlockId DiskBlock) (u : Update)
    (l : List Record) : IProp GF :=
  iprop(∃ (us : List Update) (start : Start) (rs : List LogRecord),
    ghostMapElem γ.txs t (.own 1) (TxState.active old us (some u)) ∗ isStart γ start ∗
    ⌜l = start.logWith (rs ++ [.update t u])⌝)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

theorem ownLogRecord_op {v : logRecord} {r : LogRecord} :
    ownLogRecord (GF := GF) v r ⊢ ⌜v.op' = r.op ∧ v.txnum' = r.txnum.getD (W64 0)⌝ := by
  unfold ownLogRecord
  iintro ⟨$, -⟩

/-! ## Maps of propositions -/

/-- One witness for each key -/
theorem bigSepM_choose {K V B : Type} [DecidableEq K] {Φ : K → V → B → IProp GF} (m : GMap K V) :
    ([∗map] k ↦ x ∈ m, ∃ y, Φ k x y) ⊢ ∃ m' : GMap K B,
      ⌜∀ k, (m' !! k).isSome = (m !! k).isSome⌝ ∗
      [∗map] k ↦ y ∈ m', ∃ x, ⌜m !! k = some x⌝ ∗ Φ k x y := by
  induction m using Std.LawfulFiniteMap.induction_on with
  | hemp =>
    iintro -
    iexists (∅ : GMap K B)
    isplitr
    · ipureintro; exact fun _ => rfl
    · iapply BigSepM.bigSepM_empty.2; itrivial
  | hins k x m hk ih =>
    have hk : m !! k = none := hk
    iintro H
    icases (BigSepM.bigSepM_insert hk).1 $$ H with ⟨⟨%y, Hy⟩, H⟩
    icases ih $$ H with ⟨%m', %hdom, H⟩
    have hk' : m' !! k = none := by
      have := hdom k; rw [hk] at this; simpa using this
    have hl : ∀ k', (GMap.insert k x m) !! k' = if k = k' then some x else m !! k' :=
      fun k' => GMap.lookup_insert_eq_iff _ _ _ _
    iexists (GMap.insert k y m')
    isplitr
    · ipureintro
      intro k'
      show _ = ((GMap.insert k x m) !! k').isSome
      rw [hl, GMap.lookup_insert_eq_iff]
      split
      · rfl
      · exact hdom k'
    · iapply (BigSepM.bigSepM_insert hk').2
      isplitl [Hy]
      · iexists x
        iframe Hy
        ipureintro
        exact (hl k).trans (ite_eq_left rfl)
      · iapply BigSepM.bigSepM_mono (Φ := fun k' y => iprop(∃ x, ⌜m !! k' = some x⌝ ∗ Φ k' x y)) ?_ $$ H
        intro k' y' hy'
        have hne : k ≠ k' := by rintro rfl; rw [show m' !! k = some y' from hy'] at hk'; cases hk'
        iintro ⟨%x', %hx', H⟩
        iexists x'
        iframe H
        ipureintro
        exact (hl k').trans ((ite_eq_right hne).trans hx')

theorem bigSepM_fmap {K V V' : Type} [DecidableEq K] (f : V → V') (Φ : K → V' → IProp GF)
    (m : GMap K V) :
    ([∗map] k ↦ y ∈ GMap.fmap f m, Φ k y) ⊣⊢ [∗map] k ↦ x ∈ m, Φ k (f x) := by
  induction m using Std.LawfulFiniteMap.induction_on with
  | hemp =>
    have : GMap.fmap f (∅ : GMap K V) = ∅ := GMap.ext fun _ => rfl
    show ([∗map] k ↦ y ∈ GMap.fmap f (∅ : GMap K V), Φ k y) ⊣⊢ [∗map] k ↦ x ∈ (∅ : GMap K V), _
    rw [this]
    exact BigSepM.bigSepM_empty.trans BigSepM.bigSepM_empty.symm
  | hins k x m hk ih =>
    have hk : m !! k = none := hk
    have hk' : GMap.fmap f m !! k = none := by simp [hk]
    show ([∗map] k ↦ y ∈ GMap.fmap f (GMap.insert k x m), Φ k y) ⊣⊢
      [∗map] k ↦ x ∈ GMap.insert k x m, Φ k (f x)
    rw [show GMap.fmap f (GMap.insert k x m) = GMap.insert k (f x) (GMap.fmap f m) from
      GMap.fmap_insert _ _ _ _]
    exact (BigSepM.bigSepM_insert hk').trans
      ((sep_congr_right ih).trans (BigSepM.bigSepM_insert (Φ := fun k x => Φ k (f x)) hk).symm)

/-! ## Transaction numbers -/

theorem ownNumbers_next {γ : RecoveryNames} {n : Nat} (h : n < 2 ^ 64) :
    ⊢ ownNumbers (GF := GF) γ n ==∗ ownNumbers γ (n + 1) ∗ unusedTx γ (W64 n) := by
  unfold ownNumbers unusedTx
  iintro ⟨%used, H, %Hused⟩
  have hn : uint.nat (W64 n) = n := by word
  have hnone : used !! W64 n = none := by
    cases e : used !! W64 n with
    | none => rfl
    | some _ => have := Hused (W64 n) (by rw [e]; rfl); omega
  imod ghost_map_insert (W64 n) () hnone $$ H with ⟨H, Ht⟩
  imodintro
  iframe Ht
  iexists _
  iframe H
  ipureintro
  intro t ht
  rw [GMap.lookup_insert_eq_iff] at ht
  split at ht
  · rename_i e; subst e; omega
  · exact Nat.lt_succ_of_lt (Hused t ht)

/-! ## Facts that the ownership gives about the state -/

theorem ownRecovery_block {γ : RecoveryNames} {σ : RecoveryState} {start : Start} {blk : BlockId}
    {q q' : Qp} {h : BlockHistory} {w : Option w64} :
    ⊢ ownRecovery (GF := GF) γ σ start -∗ ownBlock γ.buffer blk q h -∗
      ghostMapElem γ.writers blk (.own q') w -∗
      ⌜∃ b : LoggedBlock, σ.blocks !! blk = some b ∧ b.versions = h ∧ b.writer = w⌝ := by
  unfold ownRecovery
  iintro H Hb Hw
  iNamed H
  ihave %hw := ghost_map_lookup $$ Hwriters Hw
  obtain ⟨b, hbw, hb⟩ := (GMap.lookup_fmap_Some _ _ _ _).1 hw
  have hv : GMap.fmap (·.versions) σ.blocks !! blk = some b.versions := by simp [hb]
  icases BigSepM.bigSepM_lookup_acc hv $$ Hversions with ⟨Hb', -⟩
  unfold ownBlock
  ihave %heq := ghostMapElem_agree $$ Hb' Hb
  ipureintro
  exact ⟨b, hb, heq, hbw⟩

theorem ownRecovery_tx {γ : RecoveryNames} {σ : RecoveryState} {start : Start} {t : w64}
    {dq : DFrac} {s : TxState} :
    ⊢ ownRecovery (GF := GF) γ σ start -∗ ghostMapElem γ.txs t dq s -∗ ⌜σ.txs !! t = some s⌝ := by
  unfold ownRecovery
  iintro H Ht
  iNamed H
  iapply ghost_map_lookup $$ Htxs Ht

end lemmas

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
