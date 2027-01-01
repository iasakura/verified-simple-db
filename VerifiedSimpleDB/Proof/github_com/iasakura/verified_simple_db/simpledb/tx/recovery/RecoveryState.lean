/-
What the recovery manager knows about the log, the transactions and the blocks: pure definitions,
and the proofs that each step keeps the state well-formed. The main property is `Recoverable`.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.LogRecord

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.iasakura.verified_simple_db.simpledb.tx.recovery

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer

section
variable [GooseExts]

/-- What `Recover` has left at the start of the program. -/
structure Start where
  /-- The log, up to the checkpoint record of `Recover`. -/
  log : List Record
  /-- The contents of the blocks. -/
  blocks : GMap BlockId DiskBlock

/-- The log after `Recover`, when the records `rs` were appended to it. -/
def Start.logWith (start : Start) (rs : List LogRecord) : List Record :=
  start.log ++ rs.map LogRecord.encode

/-- A transaction. -/
inductive TxState where
  /-- It has not ended. `old` are the blocks that it has changed, with their contents before its
  first change, and `updates` are its changes, in their order. `pending` is a change whose record
  is in the log, while the block does not have it yet. -/
  | active (old : GMap BlockId DiskBlock) (updates : List Update) (pending : Option Update)
  /-- `new` are the blocks that it has changed, with their contents at its commit. -/
  | committed (new : GMap BlockId DiskBlock)
  | rolledBack

/-- The blocks that the transaction has changed for good, with their contents at its commit. -/
def TxState.writes : TxState → GMap BlockId DiskBlock
  | .committed new => new
  | _ => ∅

/-- A block. -/
structure LoggedBlock where
  /-- Its versions. -/
  versions : BlockHistory
  /-- Its versions at a write of the block to disk. Since then, the disk holds the last of them or a
  later one. -/
  flushed : BlockHistory
  /-- The transaction that has changed the block and has not ended. -/
  writer : Option w64

/-- The state since `Recover`. -/
structure RecoveryState where
  /-- The records that were appended to the log. -/
  records : List LogRecord
  txs : GMap w64 TxState
  blocks : GMap BlockId LoggedBlock

/-- The blocks that the transaction `t` has changed for good, with their contents at its commit. -/
def RecoveryState.writes (σ : RecoveryState) (t : w64) : GMap BlockId DiskBlock :=
  match σ.txs !! t with
  | some s => s.writes
  | none => ∅

/-- If the program crashes, `Recover` gives the block `blk` the contents that the committed
transactions have left.

A crash leaves some records `rs` of the log on disk, and a version `v` of the block. It is not older
than the write `b.flushed`, and the records that it and the versions before need are in `rs`. -/
def Recoverable (start : Start) (writes : w64 → GMap BlockId DiskBlock) (records : List LogRecord)
    (blk : BlockId) (b : LoggedBlock) : Prop :=
  ∀ (vs : BlockHistory) (v : BlockVersion) (rs : List LogRecord),
    vs ++ [v] <+: b.versions → b.flushed <+: vs ++ [v] →
    rs <+: records → (∀ v' ∈ vs ++ [v], v'.log <+: start.logWith rs) →
    committedBlock start.blocks writes rs blk = recoverBlock rs blk v.contents

/-- The versions of the block are on disk only if the record `r` is. -/
def LoggedBlock.Needs (b : LoggedBlock) (start : Start) (records : List LogRecord)
    (r : LogRecord) : Prop :=
  ∀ rs, rs <+: records → (∀ v ∈ b.versions, v.log <+: start.logWith rs) → r ∈ rs

/-- The last change of the block is one of the transaction `t`. -/
def LoggedBlock.ChangedBy (b : LoggedBlock) (t : w64) : Prop :=
  ∃ vs v, b.versions = vs ++ [v] ∧ v.tx = t

/-- A transaction that has not ended. -/
structure RecoveryState.Active (σ : RecoveryState) (start : Start) (t : w64)
    (old : GMap BlockId DiskBlock) (updates : List Update) (pending : Option Update) : Prop where
  records : σ.records.filter (fun r => r.txnum = some t) =
    .start t :: (updates ++ pending.toList).map (.update t)
  /-- No other transaction that has not ended has changed a block of `old`. Until the end of `t`, the
  committed contents of the block are the ones before its first change. -/
  before : ∀ blk c, old !! blk = some c → (∃ b, σ.blocks !! blk = some b ∧ b.writer = some t) ∧
    committedBlock start.blocks σ.writes σ.records blk = c ∧
    ∃ u ∈ updates ++ pending.toList, u.blk = blk
  changed : ∀ u ∈ updates ++ pending.toList, (old !! u.blk).isSome
  written : ∀ u ∈ updates, ∃ b, σ.blocks !! u.blk = some b ∧ b.ChangedBy t ∧
    b.Needs start σ.records (.update t u)

structure RecoveryState.Wf (σ : RecoveryState) (start : Start) : Prop where
  recoverable : ∀ blk b, σ.blocks !! blk = some b →
    Recoverable start σ.writes σ.records blk b
  flushed : ∀ blk b, σ.blocks !! blk = some b → b.flushed <+: b.versions
  length : ∀ blk b v, σ.blocks !! blk = some b → v ∈ b.versions → v.contents.length = diskBlockSize
  log : ∀ blk b v, σ.blocks !! blk = some b → v ∈ b.versions → v.log <+: start.logWith σ.records
  /-- Every record belongs to a transaction. -/
  known : ∀ r ∈ σ.records, ∃ t, r.txnum = some t ∧ (σ.txs !! t).isSome
  update : ∀ t u, .update t u ∈ σ.records → u.InBlock ∧ (σ.blocks !! u.blk).isSome
  /-- After the last change of a transaction that has ended, the log has the record of its end. -/
  ended : ∀ rs1 t u rs2, σ.records = rs1 ++ .update t u :: rs2 →
    (∃ old us p, σ.txs !! t = some (.active old us p)) ∨ Finished rs2 t
  active : ∀ t old us p, σ.txs !! t = some (.active old us p) → σ.Active start t old us p
  writer : ∀ blk b t, σ.blocks !! blk = some b → b.writer = some t →
    ∃ old us p, σ.txs !! t = some (.active old us p) ∧ (old !! blk).isSome
  committed : ∀ t new blk, σ.txs !! t = some (.committed new) → (new !! blk).isSome →
    (σ.blocks !! blk).isSome

/-! ## Facts about a well-formed state -/

theorem Start.logWith_append (start : Start) (rs : List LogRecord) (r : LogRecord) :
    start.logWith (rs ++ [r]) = start.logWith rs ++ [r.encode] := by
  simp [Start.logWith]

theorem Start.logWith_prefix (start : Start) {rs rs' : List LogRecord} (h : rs <+: rs') :
    start.logWith rs <+: start.logWith rs' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l.map LogRecord.encode, by simp [Start.logWith]⟩

theorem Recoverable.congr {start : Start} {writes writes' : w64 → GMap BlockId DiskBlock}
    {records : List LogRecord} {blk : BlockId} {b : LoggedBlock}
    (h : Recoverable start writes records blk b)
    (hw : ∀ t, .commit t ∈ records → writes' t = writes t) :
    Recoverable start writes' records blk b := fun vs v rs h1 h2 h3 h4 => by
  rw [committedBlock_congr _ fun t ht => hw t (h3.subset ht)]
  exact h vs v rs h1 h2 h3 h4

/-- A new record of the log -/
theorem Recoverable.append {start : Start} {writes : w64 → GMap BlockId DiskBlock}
    {records : List LogRecord} {blk : BlockId} {b : LoggedBlock} {r : LogRecord}
    (h : Recoverable start writes records blk b)
    (hnew : ∀ vs v, vs ++ [v] <+: b.versions → b.flushed <+: vs ++ [v] →
      committedBlock start.blocks writes (records ++ [r]) blk =
        recoverBlock (records ++ [r]) blk v.contents) :
    Recoverable start writes (records ++ [r]) blk b := fun vs v rs h1 h2 h3 h4 => by
  rcases List.prefix_concat_iff.mp h3 with rfl | h3
  · exact hnew vs v h1 h2
  · exact h vs v rs h1 h2 h3 h4

theorem RecoveryState.Wf.current {σ : RecoveryState} {start : Start} (H : σ.Wf start)
    {blk : BlockId} {b : LoggedBlock} (hb : σ.blocks !! blk = some b) {vs : BlockHistory}
    {v : BlockVersion} (h1 : vs ++ [v] <+: b.versions) (h2 : b.flushed <+: vs ++ [v]) :
    committedBlock start.blocks σ.writes σ.records blk =
      recoverBlock σ.records blk v.contents :=
  H.recoverable blk b hb vs v _ h1 h2 List.prefix_rfl fun _ hv' => H.log _ _ _ hb (h1.subset hv')

theorem RecoveryState.Wf.inBlock {σ : RecoveryState} {start : Start} (H : σ.Wf start) :
    ∀ t u, .update t u ∈ σ.records → u.InBlock := fun t u h => (H.update t u h).1

theorem RecoveryState.Active.not_finished {σ : RecoveryState} {start : Start} {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (h : σ.Active start t old us p) : ¬ Finished σ.records t := by
  have key : ∀ r ∈ σ.records, r.txnum = some t → r = .start t ∨ ∃ u, r = .update t u := by
    intro r hr ht
    have : r ∈ σ.records.filter (fun r => r.txnum = some t) := by simp [hr, ht]
    rw [h.records] at this
    rcases List.mem_cons.mp this with h | h
    · exact .inl h
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp h; exact .inr ⟨u, rfl⟩
  rintro (h | h) <;> rcases key _ h rfl with h | ⟨u, h⟩ <;> cases h

theorem RecoveryState.Active.mem_update {σ : RecoveryState} {start : Start} {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (h : σ.Active start t old us p) (u : Update) :
    .update t u ∈ σ.records ↔ u ∈ us ++ p.toList := by
  have : .update t u ∈ σ.records ↔ .update t u ∈ σ.records.filter (fun r => r.txnum = some t) := by
    simp [LogRecord.txnum]
  rw [this, h.records]; simp

theorem RecoveryState.Active.updatesOf {σ : RecoveryState} {start : Start} {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (h : σ.Active start t old us p) : updatesOf t σ.records = us ++ p.toList := by
  have h1 : ∀ rs : List LogRecord, recovery.updatesOf t rs =
      recovery.updatesOf t (rs.filter fun r => r.txnum = some t) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | checkpoint => exact ih
      | update t' u =>
        by_cases e : t' = t
        · subst e
          rw [List.filter_cons_of_pos (by simp [LogRecord.txnum])]
          simp only [recovery.updatesOf, List.filterMap_cons, ite_true] at ih ⊢
          rw [ih]
        · rw [List.filter_cons_of_neg (by simp [LogRecord.txnum, e])]
          simp only [recovery.updatesOf, List.filterMap_cons, ite_eq_right e] at ih ⊢
          exact ih
      | start t' | commit t' | rollback t' =>
        rw [List.filter_cons]
        split <;> exact ih
  have h2 : ∀ us : List Update, recovery.updatesOf t (us.map (.update t)) = us := by
    intro us
    induction us with
    | nil => rfl
    | cons u us ih =>
      simp only [recovery.updatesOf, List.map_cons, List.filterMap_cons, ite_true] at ih ⊢
      rw [ih]
  rw [h1, h.records]
  exact h2 _

/-- The changes of the block `blk` are those of `t`, if `t` has changed it and has not ended. -/
theorem RecoveryState.Wf.onlyBy {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (ht : σ.txs !! t = some (.active old us p)) {blk : BlockId} (hb : (old !! blk).isSome) :
    OnlyBy σ.records blk t := by
  intro rs1 t' u rs2 he hu
  rcases H.ended _ _ _ _ he with ⟨old', us', p', ht'⟩ | h
  · left
    have hm : u ∈ us' ++ p'.toList := ((H.active _ _ _ _ ht').mem_update u).mp (by rw [he]; simp)
    have h' := (H.active _ _ _ _ ht').changed u hm
    rw [hu] at h'
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp h'
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨⟨b1, h1, w1⟩, -⟩ := (H.active _ _ _ _ ht').before _ _ hc'
    obtain ⟨⟨b2, h2, w2⟩, -⟩ := (H.active _ _ _ _ ht).before _ _ hc
    obtain rfl : b1 = b2 := Option.some.inj (h1.symm.trans h2)
    exact Option.some.inj (w1.symm.trans w2)
  · exact .inr h

/-- The undo of the changes of a transaction restores what the blocks held before its first
change. -/
theorem RecoveryState.Wf.undoAll {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update}
    (ht : σ.txs !! t = some (.active old us none)) {blk : BlockId} {c : DiskBlock}
    (hc : old !! blk = some c) {b : LoggedBlock} (hb : σ.blocks !! blk = some b)
    {vs : BlockHistory} {v : BlockVersion} (hv : b.versions = vs ++ [v]) :
    undoAll us blk v.contents = c := by
  have HA := H.active _ _ _ _ ht
  have h1 := H.current hb (vs := vs) (v := v) (by rw [hv]; exact List.prefix_rfl)
    (hv ▸ H.flushed _ _ hb)
  rw [(HA.before _ _ hc).2.1, recoverBlock_active (H.onlyBy ht (by simp [hc])) HA.not_finished,
    HA.updatesOf] at h1
  simpa using h1.symm

theorem RecoveryState.writes_insert_active {σ : RecoveryState} {t : w64}
    (h : (σ.txs !! t) = none ∨ ∃ old us p, σ.txs !! t = some (.active old us p))
    (old : GMap BlockId DiskBlock) (us : List Update) (p : Option Update) (records : List LogRecord)
    (blocks : GMap BlockId LoggedBlock) :
    RecoveryState.writes ⟨records, σ.txs.insert t (.active old us p), blocks⟩ = σ.writes := by
  funext t'
  simp only [RecoveryState.writes, GMap.lookup_insert_eq_iff]
  by_cases e : t = t'
  · subst e
    rw [ite_eq_left rfl]
    rcases h with h | ⟨old, us, p, h⟩ <;> rw [h] <;> rfl
  · rw [ite_eq_right e]

/-! ## The steps of the program -/

theorem LoggedBlock.Needs.append {b : LoggedBlock} {start : Start} {records : List LogRecord}
    {r : LogRecord} (h : b.Needs start records r) (hr : r ∈ records) (r' : LogRecord) :
    b.Needs start (records ++ [r']) r := fun rs h1 h2 => by
  rcases List.prefix_concat_iff.mp h1 with rfl | h1
  · exact List.mem_append_left _ hr
  · exact h rs h1 h2

/-- A record of the log after a new one was appended -/
theorem split_concat {rs rs1 rs2 : List LogRecord} {r x : LogRecord}
    (h : rs ++ [r] = rs1 ++ x :: rs2) :
    (rs2 = [] ∧ r = x ∧ rs1 = rs) ∨ ∃ rs2', rs2 = rs2' ++ [r] ∧ rs = rs1 ++ x :: rs2' := by
  rcases List.eq_nil_or_concat rs2 with rfl | ⟨rs2', r', rfl⟩
  · have := List.append_singleton_inj.mp h
    exact .inl ⟨rfl, this.2, this.1.symm⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    have := List.append_singleton_inj.mp h
    exact .inr ⟨rs2', by rw [this.2, List.concat_eq_append], this.1⟩

/-- A step of another transaction -/
theorem RecoveryState.Active.step {σ σ' : RecoveryState} {start : Start} {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (h : σ.Active start t old us p)
    (hrec : σ'.records = σ.records ∨
      ∃ r t', σ'.records = σ.records ++ [r] ∧ r.txnum = some t' ∧ t' ≠ t)
    (hblk : ∀ blk, (old !! blk).isSome → σ'.blocks !! blk = σ.blocks !! blk)
    (hcom : ∀ blk, (old !! blk).isSome → committedBlock start.blocks σ'.writes σ'.records blk =
      committedBlock start.blocks σ.writes σ.records blk) :
    σ'.Active start t old us p where
  records := by
    rcases hrec with hrec | ⟨r, t', hrec, hr, hne⟩
    · rw [hrec]; exact h.records
    · rw [hrec, List.filter_append, h.records, List.filter_cons_of_neg (by simp [hr, hne])]
      simp
  before := fun blk c hc => by
    rw [hblk _ (by simp [hc]), hcom _ (by simp [hc])]; exact h.before blk c hc
  changed := h.changed
  written := fun u hu => by
    obtain ⟨b, hb, h1, h2⟩ := h.written u hu
    refine ⟨b, by rw [hblk _ (h.changed u (List.mem_append_left _ hu))]; exact hb, h1, ?_⟩
    rcases hrec with hrec | ⟨r, t', hrec, -, -⟩
    · rw [hrec]; exact h2
    · rw [hrec]; exact h2.append ((h.mem_update u).mpr (List.mem_append_left _ hu)) r

/-- The blocks of the committed transactions, after a transaction got a state that is not `.committed` -/
theorem RecoveryState.Wf.committed_insert {σ : RecoveryState} {start : Start} (H : σ.Wf start)
    {t : w64} {s : TxState} (hs : ∀ new, s ≠ .committed new) (t' : w64) (new : GMap BlockId DiskBlock)
    (blk : BlockId) (h : σ.txs.insert t s !! t' = some (.committed new)) (hn : (new !! blk).isSome) :
    (σ.blocks !! blk).isSome := by
  rw [GMap.lookup_insert_eq_iff] at h
  split at h
  · exact absurd (Option.some.inj h) (hs new)
  · exact H.committed _ _ _ h hn

/-- A transaction starts. -/
theorem RecoveryState.Wf.begin {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    (ht : σ.txs !! t = none) :
    RecoveryState.Wf ⟨σ.records ++ [.start t], σ.txs.insert t (.active ∅ [] none), σ.blocks⟩ start := by
  have hw := RecoveryState.writes_insert_active (.inl ht) ∅ [] none (σ.records ++ [.start t]) σ.blocks
  have hins : ∀ t', (σ.txs !! t').isSome →
      (σ.txs.insert t (.active ∅ [] none)) !! t' = σ.txs !! t' := fun t' h => by
    rw [GMap.lookup_insert_eq_iff, ite_eq_right]
    rintro rfl; simp [ht] at h
  have hcom : ∀ blk, committedBlock start.blocks σ.writes (σ.records ++ [.start t]) blk =
      committedBlock start.blocks σ.writes σ.records blk := fun blk => by
    rw [committedBlock_append]
  constructor
  case recoverable =>
    intro blk b hb
    rw [hw]
    refine (H.recoverable blk b hb).append fun vs v h1 h2 => ?_
    rw [hcom, recoverBlock_start]
    exact H.current hb h1 h2
  case flushed => exact H.flushed
  case length => exact H.length
  case log =>
    intro blk b v hb hv
    exact (H.log blk b v hb hv).trans (start.logWith_prefix (List.prefix_append _ [LogRecord.start t]))
  case known =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t', h1, h2⟩ := H.known r hr
      exact ⟨t', h1, by rw [hins t' h2]; exact h2⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨t, rfl, by simp⟩
  case update =>
    intro t' u hr
    rcases List.mem_append.mp hr with hr | hr
    · exact H.update t' u hr
    · simp at hr
  case ended =>
    intro rs1 t' u rs2 h
    rcases split_concat h with ⟨-, h0, -⟩ | ⟨rs2', rfl, h0⟩
    · cases h0
    · rcases H.ended _ _ _ _ h0 with ⟨old, us, p, h⟩ | h
      · exact .inl ⟨old, us, p, by rw [hins t' (by simp [h])]; exact h⟩
      · exact .inr (Finished.append.mpr (.inl h))
  case active =>
    intro t' old us p h
    rw [GMap.lookup_insert_eq_iff] at h
    split at h
    · rename_i e; subst e
      injection h with h; injection h with h1 h2 h3; subst h1 h2 h3
      have hnil : σ.records.filter (fun r => r.txnum = some t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr h
        obtain ⟨t', h1, h2⟩ := H.known r hr
        rw [h1] at h; simp at h; subst h; simp [ht] at h2
      refine ⟨?_, fun blk c h => by simp at h, fun u h => by simp at h, fun u h => by simp at h⟩
      rw [List.filter_append, hnil]; simp [LogRecord.txnum]
    · rename_i e
      exact (H.active _ _ _ _ h).step (.inr ⟨_, t, rfl, rfl, e⟩) (fun _ _ => rfl)
        fun blk _ => by rw [hw]; exact hcom blk
  case writer =>
    intro blk b t' hb hwr
    obtain ⟨old, us, p, h1, h2⟩ := H.writer blk b t' hb hwr
    exact ⟨old, us, p, by rw [hins t' (by simp [h1])]; exact h1, h2⟩
  case committed => exact H.committed_insert (fun _ h => by cases h)

theorem undoAll_ne {us : List Update} {blk : BlockId} (h : ∀ u ∈ us, u.blk ≠ blk) (c : DiskBlock) :
    undoAll us blk c = c := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have ih := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    unfold undoAll at ih ⊢
    rw [List.foldr_cons, ih, Update.undo, ite_eq_right (h u List.mem_cons_self)]

/-- The blocks of two transactions that have not ended -/
theorem RecoveryState.Wf.disjoint {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t t' : w64}
    {old old' : GMap BlockId DiskBlock} {us us' : List Update} {p p' : Option Update}
    (ht : σ.txs !! t = some (.active old us p)) (ht' : σ.txs !! t' = some (.active old' us' p'))
    {blk : BlockId} (h : (old !! blk).isSome) (h' : (old' !! blk).isSome) : t = t' := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp h'
  obtain ⟨⟨b1, h1, w1⟩, -⟩ := (H.active _ _ _ _ ht).before _ _ hc
  obtain ⟨⟨b2, h2, w2⟩, -⟩ := (H.active _ _ _ _ ht').before _ _ hc'
  obtain rfl : b1 = b2 := Option.some.inj (h1.symm.trans h2)
  exact Option.some.inj (w1.symm.trans w2)

/-- The committed contents of a block that no transaction has changed but those that have ended. -/
theorem RecoveryState.Wf.committed_current {σ : RecoveryState} {start : Start} (H : σ.Wf start)
    {t : w64} {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (ht : σ.txs !! t = some (.active old us p)) {blk : BlockId} {b : LoggedBlock}
    (hb : σ.blocks !! blk = some b) (hw : b.writer = none) {vs : BlockHistory} {v : BlockVersion}
    (hv : b.versions = vs ++ [v]) :
    committedBlock start.blocks σ.writes σ.records blk = v.contents := by
  have HA := H.active _ _ _ _ ht
  have hnot : ∀ t' old' us' p', σ.txs !! t' = some (.active old' us' p') → ¬ (old' !! blk).isSome := by
    intro t' old' us' p' ht' h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨b1, h1, w1⟩, -⟩ := (H.active _ _ _ _ ht').before _ _ hc
    obtain rfl : b1 = b := Option.some.inj (h1.symm.trans hb)
    rw [hw] at w1; cases w1
  rw [H.current hb (vs := vs) (v := v) (by rw [hv]; exact List.prefix_rfl)
    (hv ▸ H.flushed _ _ hb), recoverBlock_active (t := t) ?_ HA.not_finished, HA.updatesOf,
    undoAll_ne]
  · intro u hu e
    exact hnot _ _ _ _ ht (e ▸ HA.changed u hu)
  · intro rs1 t' u rs2 he hu
    rcases H.ended _ _ _ _ he with ⟨old', us', p', ht'⟩ | h
    · have HA' := H.active _ _ _ _ ht'
      exact absurd (hu ▸ HA'.changed u ((HA'.mem_update u).mp (by rw [he]; simp)))
        (hnot _ _ _ _ ht')
    · exact .inr h

theorem mix_rangeAt {c c' : DiskBlock} {off len : Nat} (h : off + len ≤ c.length)
    (h' : off + len ≤ c'.length) : Mix c c' (updateBytes c off (rangeAt c' off len)) := by
  intro p
  have hl := rangeAt_length c' off len h'
  rw [updateBytes_getElem? (by rw [hl]; exact h), hl]
  split
  · right
    rename_i hp
    rw [rangeAt, subslice, List.getElem?_drop, List.getElem?_take, ite_eq_left (by omega)]
    congr 1; omega
  · exact .inl rfl

/-- The transaction `t` appends the record of a change `u` of the block `u.blk`. The record keeps what
the change is about to overwrite. -/
theorem RecoveryState.Wf.logUpdate {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update}
    (ht : σ.txs !! t = some (.active old us none)) {u : Update} {b : LoggedBlock}
    (hb : σ.blocks !! u.blk = some b) (hw : b.writer = none ∨ b.writer = some t)
    {vs : BlockHistory} {v : BlockVersion} (hv : b.versions = vs ++ [v]) (hu : u.InBlock)
    (hold : u.old = rangeAt v.contents (uint.nat u.offset) u.old.length) :
    RecoveryState.Wf ⟨σ.records ++ [.update t u],
      σ.txs.insert t (.active (old ∪ {[u.blk := v.contents]}) us (some u)),
      σ.blocks.insert u.blk { b with writer := some t }⟩ start := by
  have HA := H.active _ _ _ _ ht
  have hwr := RecoveryState.writes_insert_active (.inr ⟨_, _, _, ht⟩) (old ∪ {[u.blk := v.contents]})
    us (some u) (σ.records ++ [.update t u]) (σ.blocks.insert u.blk { b with writer := some t })
  have hcom : ∀ blk, committedBlock start.blocks σ.writes (σ.records ++ [.update t u]) blk =
      committedBlock start.blocks σ.writes σ.records blk := fun blk => by
    rw [committedBlock_append]
  have hins : ∀ t', t' ≠ t →
      (σ.txs.insert t (.active (old ∪ {[u.blk := v.contents]}) us (some u))) !! t' = σ.txs !! t' :=
    fun t' h => by rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm h)]
  -- the versions of the blocks do not change
  have hblk : ∀ blk b', (σ.blocks.insert u.blk { b with writer := some t }) !! blk = some b' →
      ∃ b0, σ.blocks !! blk = some b0 ∧ b0.versions = b'.versions ∧ b0.flushed = b'.flushed ∧
        (blk = u.blk ∧ b'.writer = some t ∨ blk ≠ u.blk ∧ b' = b0) := by
    intro blk b' h
    rw [GMap.lookup_insert_eq_iff] at h
    split at h
    · rename_i e; subst e
      obtain rfl := Option.some.inj h
      exact ⟨b, hb, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i e
      exact ⟨b', h, rfl, rfl, .inr ⟨Ne.symm e, rfl⟩⟩
  have hsome : ∀ blk, (σ.blocks !! blk).isSome →
      ((σ.blocks.insert u.blk { b with writer := some t }) !! blk).isSome := fun blk h => by
    rw [GMap.lookup_insert_eq_iff]; split
    · rfl
    · exact h
  have hnone : b.writer = none → old !! u.blk = none := fun h => by
    cases hc : old !! u.blk with
    | none => rfl
    | some c =>
      obtain ⟨⟨b1, h1, w1⟩, -⟩ := HA.before _ _ hc
      obtain rfl : b1 = b := Option.some.inj (h1.symm.trans hb)
      rw [h] at w1; cases w1
  have holdt : b.writer = some t → (old !! u.blk).isSome := fun h => by
    obtain ⟨old', us', p', h1, h2⟩ := H.writer _ _ _ hb h
    rw [ht] at h1; injection h1 with h1; injection h1 with h1; subst h1
    exact h2
  have hvl : v.contents.length = diskBlockSize := H.length _ _ v hb (by rw [hv]; simp)
  constructor
  case recoverable =>
    intro blk b' hb'
    obtain ⟨b0, hb0, hver, hfl, -⟩ := hblk _ _ hb'
    rw [hwr]
    have h0 := H.recoverable _ _ hb0
    unfold Recoverable at h0
    rw [hver, hfl] at h0
    refine Recoverable.append h0 fun vs' v' h1 h2 => ?_
    rw [← hver] at h1; rw [← hfl] at h2
    have hcur := H.current hb0 h1 h2
    have hl' := H.length _ _ v' hb0 (h1.subset (by simp))
    rw [hcom, recoverBlock_update _ (fs := []) (by simp [Ends]) _ (by simp [Finished]),
      List.append_nil, hcur, Update.undo]
    split
    · rename_i e; subst e
      obtain rfl : b0 = b := Option.some.inj (hb0.symm.trans hb)
      have hcurv := H.current hb (vs := vs) (v := v) (by rw [hv]; exact List.prefix_rfl)
        (hv ▸ H.flushed _ _ hb)
      unfold Update.InBlock at hu
      refine (recoverBlock_mix (c' := v.contents) H.inBlock hl' hvl ?_ ?_ ?_).symm
      · rw [updateBytes_length _ _ _ (by omega)]; exact hl'
      · rw [hold]
        exact mix_rangeAt (by omega) (by omega)
      · exact hcur.symm.trans hcurv
    · rfl
  case flushed =>
    intro blk b' hb'
    obtain ⟨b0, hb0, hver, hfl, -⟩ := hblk _ _ hb'
    exact hver ▸ hfl ▸ H.flushed _ _ hb0
  case length =>
    intro blk b' v' hb' hv'
    obtain ⟨b0, hb0, hver, -⟩ := hblk _ _ hb'
    exact H.length _ _ _ hb0 (hver ▸ hv')
  case log =>
    intro blk b' v' hb' hv'
    obtain ⟨b0, hb0, hver, -⟩ := hblk _ _ hb'
    exact (H.log _ _ _ hb0 (hver ▸ hv')).trans (start.logWith_prefix (List.prefix_append _ _))
  case known =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t', h1, h2⟩ := H.known r hr
      refine ⟨t', h1, ?_⟩
      show ((GMap.insert _ _ _) !! t').isSome
      rw [GMap.lookup_insert_eq_iff]; split
      · rfl
      · exact h2
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨t, rfl, by simp⟩
  case update =>
    intro t' u' hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨(H.update t' u' hr).1, hsome _ (H.update t' u' hr).2⟩
    · obtain ⟨rfl, rfl⟩ : t' = t ∧ u' = u := by simpa using hr
      exact ⟨hu, hsome _ (by simp [hb])⟩
  case ended =>
    intro rs1 t' u' rs2 h
    by_cases e : t' = t
    · subst e; exact .inl ⟨_, _, _, GMap.lookup_insert _ _ _⟩
    · rcases split_concat h with ⟨-, h0, -⟩ | ⟨rs2', rfl, h0⟩
      · injection h0 with h0; exact absurd h0.symm e
      · rcases H.ended _ _ _ _ h0 with ⟨old, us, p, h⟩ | h
        · exact .inl ⟨old, us, p, by rw [hins t' e]; exact h⟩
        · exact .inr (Finished.append.mpr (.inl h))
  case active =>
    intro t' old' us' p' h
    by_cases e : t' = t
    · subst e
      rw [GMap.lookup_insert] at h
      injection h with h; injection h with h1 h2 h3; subst h1 h2 h3
      constructor
      case records =>
        rw [List.filter_append, HA.records]; simp [LogRecord.txnum]
      case before =>
        intro blk c hc
        rw [hwr, hcom]
        rw [GMap.lookup_union, GMap.lookup_singleton_iff] at hc
        cases ho : old !! blk with
        | some c' =>
          rw [ho] at hc; obtain rfl : c' = c := by simpa using hc
          obtain ⟨⟨b0, h1, w1⟩, h2, u', h3, h4⟩ := HA.before _ _ ho
          refine ⟨?_, h2, u', List.mem_append_left _ (by simpa using h3), h4⟩
          show ∃ b', (GMap.insert _ _ _) !! blk = some b' ∧ _
          rw [GMap.lookup_insert_eq_iff]; split
          · exact ⟨_, rfl, rfl⟩
          · exact ⟨b0, h1, w1⟩
        | none =>
          rw [ho] at hc
          by_cases e : u.blk = blk
          · subst e
            obtain rfl : v.contents = c := by simpa using hc
            have hwn : b.writer = none := by
              rcases hw with hw | hw
              · exact hw
              · have := holdt hw; rw [ho] at this; cases this
            exact ⟨⟨_, GMap.lookup_insert _ _ _, rfl⟩, H.committed_current ht hb hwn hv, u, by simp,
              rfl⟩
          · simp [e] at hc
      case changed =>
        intro u' hu'
        rw [GMap.lookup_union, GMap.lookup_singleton_iff]
        rcases List.mem_append.mp hu' with hu' | hu'
        · have := HA.changed u' (List.mem_append_left _ hu')
          simp [this]
        · obtain rfl : u' = u := by simpa using hu'
          simp
      case written =>
        intro u' hu'
        obtain ⟨b0, hb0, h1, h2⟩ := HA.written u' hu'
        have h2 := h2.append ((HA.mem_update u').mpr (List.mem_append_left _ hu')) (.update t' u)
        show ∃ b', (GMap.insert _ _ _) !! u'.blk = some b' ∧ _
        rw [GMap.lookup_insert_eq_iff]; split
        · rename_i e
          rw [← e] at hb0
          obtain rfl : b0 = b := Option.some.inj (hb0.symm.trans hb)
          exact ⟨_, rfl, h1, h2⟩
        · exact ⟨b0, hb0, h1, h2⟩
    · have h' : σ.txs !! t' = some (.active old' us' p') := by rw [← hins t' e]; exact h
      refine (H.active _ _ _ _ h').step (.inr ⟨_, t, rfl, rfl, Ne.symm e⟩) (fun blk hblk => ?_)
        fun blk _ => by rw [hwr]; exact hcom blk
      show (GMap.insert _ _ _) !! blk = _
      rw [GMap.lookup_insert_eq_iff, ite_eq_right]
      rintro rfl
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hblk
      obtain ⟨⟨b1, h1, w1⟩, -⟩ := (H.active _ _ _ _ h').before _ _ hc
      obtain rfl : b1 = b := Option.some.inj (h1.symm.trans hb)
      rcases hw with hw | hw <;> rw [hw] at w1 <;> cases w1
      exact e rfl
  case writer =>
    intro blk b' t' hb' hwr'
    by_cases e : t' = t
    · subst e
      refine ⟨_, _, _, GMap.lookup_insert _ _ _, ?_⟩
      rw [GMap.lookup_union, GMap.lookup_singleton_iff]
      obtain ⟨b0, hb0, -, -, ⟨rfl, -⟩ | ⟨hne, rfl⟩⟩ := hblk _ _ hb'
      · simp
      · obtain ⟨old', us', p', h1, h2⟩ := H.writer _ _ _ hb0 hwr'
        rw [ht] at h1; injection h1 with h1; injection h1 with h1; subst h1
        simp [h2]
    · obtain ⟨b0, hb0, -, -, ⟨rfl, hw'⟩ | ⟨hne, rfl⟩⟩ := hblk _ _ hb'
      · rw [hw'] at hwr'; exact absurd (Option.some.inj hwr').symm e
      · obtain ⟨old', us', p', h1, h2⟩ := H.writer _ _ _ hb0 hwr'
        exact ⟨old', us', p', by rw [hins t' e]; exact h1, h2⟩
  case committed =>
    exact fun t' new blk h hn => hsome _ (H.committed_insert (fun _ h => by cases h) _ _ _ h hn)

/-- The transaction `t` writes the bytes `xs` over the ones that the record of its change `u` keeps.
The record is on disk before the new version is. -/
theorem RecoveryState.Wf.write {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {p : Option Update}
    (ht : σ.txs !! t = some (.active old us p)) {u : Update} (hmem : u ∈ us ++ p.toList)
    {b : LoggedBlock} (hb : σ.blocks !! u.blk = some b) {vs : BlockHistory} {v : BlockVersion}
    (hv : b.versions = vs ++ [v]) {xs : List w8} (hxs : xs.length = u.old.length) {l : List Record}
    (hl : l <+: start.logWith σ.records)
    (hneed : LoggedBlock.Needs { b with versions := b.versions ++
      [⟨updateBytes v.contents (uint.nat u.offset) xs, t, l⟩] } start σ.records (.update t u)) :
    RecoveryState.Wf { σ with blocks := σ.blocks.insert u.blk { b with versions := b.versions ++
      [⟨updateBytes v.contents (uint.nat u.offset) xs, t, l⟩] } } start := by
  have HA := H.active _ _ _ _ ht
  have hrec := (HA.mem_update u).mpr hmem
  have hin := (H.update t u hrec).1
  have hvl : v.contents.length = diskBlockSize := H.length _ _ v hb (by rw [hv]; simp)
  unfold Update.InBlock at hin
  obtain ⟨w, hw⟩ : ∃ w : BlockVersion, w = ⟨updateBytes v.contents (uint.nat u.offset) xs, t, l⟩ :=
    ⟨_, rfl⟩
  rw [← hw] at hneed ⊢
  have hwl : w.contents.length = diskBlockSize := by
    rw [hw]; show (updateBytes _ _ _).length = _
    rw [updateBytes_length _ _ _ (by omega)]; exact hvl
  have hblk : ∀ blk b', (σ.blocks.insert u.blk { b with versions := b.versions ++ [w] }) !! blk =
      some b' → (blk = u.blk ∧ b' = { b with versions := b.versions ++ [w] }) ∨
        (blk ≠ u.blk ∧ σ.blocks !! blk = some b') := by
    intro blk b' h
    rw [GMap.lookup_insert_eq_iff] at h
    split at h
    · rename_i e; exact .inl ⟨e.symm, (Option.some.inj h).symm⟩
    · rename_i e; exact .inr ⟨Ne.symm e, h⟩
  constructor
  case recoverable =>
    intro blk b' hb'
    rcases hblk _ _ hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · intro vs' v' rs h1 h2 h3 h4
      rcases List.prefix_concat_iff.mp h1 with h1 | h1
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h1
        have h0 := H.recoverable _ _ hb vs v rs (by rw [hv]; exact List.prefix_rfl)
          (hv ▸ H.flushed _ _ hb) h3 fun v'' h => h4 v'' (List.mem_append_left _ (hv ▸ h))
        refine h0.trans ?_
        refine recoverBlock_covered (fun t u h => H.inBlock t u (h3.subset h)) (hneed rs h3 h4)
          (fun h => HA.not_finished (h.imp (h3.subset ·) (h3.subset ·))) hvl hwl fun p hp => ?_
        rw [hw]; show _ = (updateBytes _ _ _)[p]?
        rw [updateBytes_getElem? (by omega), ite_eq_right (by rw [hxs]; exact hp)]
      · exact H.recoverable _ _ hb vs' v' rs h1 h2 h3 h4
    · exact H.recoverable _ _ hb'
  case flushed =>
    intro blk b' hb'
    rcases hblk _ _ hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · exact (H.flushed _ _ hb).trans (List.prefix_append _ _)
    · exact H.flushed _ _ hb'
  case length =>
    intro blk b' v' hb' hv'
    rcases hblk _ _ hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · rcases List.mem_append.mp hv' with hv' | hv'
      · exact H.length _ _ _ hb hv'
      · rw [List.mem_singleton.mp hv']; exact hwl
    · exact H.length _ _ _ hb' hv'
  case log =>
    intro blk b' v' hb' hv'
    rcases hblk _ _ hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · rcases List.mem_append.mp hv' with hv' | hv'
      · exact H.log _ _ _ hb hv'
      · rw [List.mem_singleton.mp hv', hw]; exact hl
    · exact H.log _ _ _ hb' hv'
  case known => exact H.known
  case update =>
    intro t' u' hr
    refine ⟨(H.update t' u' hr).1, ?_⟩
    show ((GMap.insert _ _ _) !! u'.blk).isSome
    rw [GMap.lookup_insert_eq_iff]; split
    · rfl
    · exact (H.update t' u' hr).2
  case ended => exact H.ended
  case active =>
    intro t' old' us' p' h
    have HA' := H.active _ _ _ _ h
    refine ⟨HA'.records, fun blk c hc => ?_, HA'.changed, fun u' hu' => ?_⟩
    · obtain ⟨⟨b0, h1, w1⟩, h2⟩ := HA'.before _ _ hc
      refine ⟨?_, h2⟩
      show ∃ b', (GMap.insert _ _ _) !! blk = some b' ∧ _
      rw [GMap.lookup_insert_eq_iff]; split
      · rename_i e; rw [← e] at h1
        obtain rfl : b0 = b := Option.some.inj (h1.symm.trans hb)
        exact ⟨_, rfl, w1⟩
      · exact ⟨b0, h1, w1⟩
    · obtain ⟨b0, h1, h2, h3⟩ := HA'.written u' hu'
      show ∃ b', (GMap.insert _ _ _) !! u'.blk = some b' ∧ _
      rw [GMap.lookup_insert_eq_iff]; split
      · rename_i e; rw [← e] at h1
        obtain rfl : b0 = b := Option.some.inj (h1.symm.trans hb)
        refine ⟨_, rfl, ⟨b0.versions, w, rfl, ?_⟩, fun rs h4 h5 => h3 rs h4 fun v hv =>
          h5 v (List.mem_append_left _ hv)⟩
        rw [hw]
        exact H.disjoint ht h (HA.changed u hmem) (e ▸ HA'.changed u' (List.mem_append_left _ hu'))
      · exact ⟨b0, h1, h2, h3⟩
  case writer =>
    intro blk b' t' hb' hwr
    rcases hblk _ _ hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · exact H.writer _ _ _ hb hwr
    · exact H.writer _ _ _ hb' hwr
  case committed =>
    intro t' new blk h hn
    show ((σ.blocks.insert u.blk _) !! blk).isSome
    rw [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact H.committed _ _ _ h hn

/-- The block has the change `u` of the transaction `t`, whose record was appended before. -/
theorem RecoveryState.Wf.pending {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    {old : GMap BlockId DiskBlock} {us : List Update} {u : Update}
    (ht : σ.txs !! t = some (.active old us (some u))) {b : LoggedBlock}
    (hb : σ.blocks !! u.blk = some b) (hc : b.ChangedBy t)
    (hneed : b.Needs start σ.records (.update t u)) :
    RecoveryState.Wf { σ with txs := σ.txs.insert t (.active old (us ++ [u]) none) } start := by
  have HA := H.active _ _ _ _ ht
  have hwr := RecoveryState.writes_insert_active (.inr ⟨_, _, _, ht⟩) old (us ++ [u]) none σ.records
    σ.blocks
  have hins : ∀ t', t' ≠ t →
      (σ.txs.insert t (.active old (us ++ [u]) none)) !! t' = σ.txs !! t' :=
    fun t' h => by rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm h)]
  constructor
  case recoverable =>
    intro blk b hb
    exact (H.recoverable blk b hb).congr fun t' _ => congrFun hwr t'
  case flushed => exact H.flushed
  case length => exact H.length
  case log => exact H.log
  case known =>
    intro r hr
    obtain ⟨t', h1, h2⟩ := H.known r hr
    refine ⟨t', h1, ?_⟩
    show ((GMap.insert _ _ _) !! t').isSome
    rw [GMap.lookup_insert_eq_iff]; split
    · rfl
    · exact h2
  case update => exact H.update
  case ended =>
    intro rs1 t' u' rs2 h
    by_cases e : t' = t
    · subst e; exact .inl ⟨_, _, _, GMap.lookup_insert _ _ _⟩
    · exact (H.ended _ _ _ _ h).imp (fun ⟨old, us, p, h⟩ => ⟨old, us, p, (hins t' e).trans h⟩) id
  case active =>
    intro t' old' us' p' h
    by_cases e : t' = t
    · subst e
      rw [GMap.lookup_insert] at h
      injection h with h; injection h with h1 h2 h3; subst h1 h2 h3
      refine ⟨by simpa using HA.records, fun blk c hc => ?_, by simpa using HA.changed,
        fun u' hu' => ?_⟩
      · rw [hwr]; simpa using HA.before blk c hc
      · rcases List.mem_append.mp hu' with hu' | hu'
        · exact HA.written u' hu'
        · obtain rfl := List.mem_singleton.mp hu'
          exact ⟨b, hb, hc, hneed⟩
    · have h' : σ.txs !! t' = some (.active old' us' p') := (hins t' e).symm.trans h
      exact (H.active _ _ _ _ h').step (.inl rfl) (fun _ _ => rfl) fun blk _ => by rw [hwr]
  case writer =>
    intro blk b' t' hb' hw'
    obtain ⟨old', us', p', h1, h2⟩ := H.writer _ _ _ hb' hw'
    by_cases e : t' = t
    · subst e
      rw [ht] at h1; injection h1 with h1; injection h1 with h1; subst h1
      exact ⟨_, _, _, GMap.lookup_insert _ _ _, h2⟩
    · exact ⟨old', us', p', (hins t' e).trans h1, h2⟩
  case committed => exact H.committed_insert (fun _ h => by cases h)

/-- The blocks after the end of a transaction that has changed the blocks of `old`. They were written
to disk before. -/
def endBlocks (old : GMap BlockId DiskBlock) (blocks : GMap BlockId LoggedBlock) :
    GMap BlockId LoggedBlock :=
  GMap.fmap (fun b : LoggedBlock => ⟨b.versions, b.versions, none⟩) (blocks.intersection old) ∪ blocks

theorem lookup_endBlocks (old : GMap BlockId DiskBlock) (blocks : GMap BlockId LoggedBlock)
    (blk : BlockId) : endBlocks old blocks !! blk = if (old !! blk).isSome then
      (blocks !! blk).map fun b => ⟨b.versions, b.versions, none⟩ else blocks !! blk := by
  unfold endBlocks
  rw [GMap.lookup_union, GMap.lookup_fmap, GMap.lookup_intersection]
  split
  · cases blocks !! blk <;> rfl
  · rfl

/-- The transaction `t` ends: `r` is its last record, and `new` what its blocks hold, which is on
disk. After a rollback, this is what they held before its first change. -/
theorem RecoveryState.Wf.finish {σ : RecoveryState} {start : Start} (H : σ.Wf start) {t : w64}
    {old new : GMap BlockId DiskBlock} {us : List Update}
    (ht : σ.txs !! t = some (.active old us none)) {r : LogRecord} {s : TxState}
    (hr : (r = .commit t ∧ s = .committed new) ∨ (r = .rollback t ∧ s = .rolledBack ∧ new = old))
    (hdom : ∀ blk, (new !! blk).isSome = (old !! blk).isSome)
    (hnew : ∀ blk c b vs v, new !! blk = some c → σ.blocks !! blk = some b →
      b.versions = vs ++ [v] → v.contents = c) :
    RecoveryState.Wf ⟨σ.records ++ [r], σ.txs.insert t s, endBlocks old σ.blocks⟩ start := by
  have HA := H.active _ _ _ _ ht
  have hrt : r.txnum = some t := by rcases hr with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ <;> rfl
  have hr' : r = .commit t ∨ r = .rollback t := hr.imp And.left And.left
  have hfr : Finished [r] t := by rcases hr' with rfl | rfl <;> simp [Finished]
  have hnu : ∀ t' u, .update t' u ≠ r := by
    intro t' u h; rcases hr' with rfl | rfl <;> cases h
  have hins : ∀ t', t' ≠ t → (σ.txs.insert t s) !! t' = σ.txs !! t' :=
    fun t' h => by rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm h)]
  obtain ⟨σ', hσ'⟩ : ∃ σ' : RecoveryState, σ' = ⟨σ.records ++ [r], σ.txs.insert t s,
    endBlocks old σ.blocks⟩ := ⟨_, rfl⟩
  have hw : ∀ t', t' ≠ t → σ'.writes t' = σ.writes t' := fun t' h => by
    rw [hσ']; simp only [RecoveryState.writes, hins t' h]
  have hwt : r = .commit t → σ'.writes t = new := fun h => by
    rcases hr with ⟨-, rfl⟩ | ⟨rfl, -, -⟩
    · rw [hσ']; simp only [RecoveryState.writes, GMap.lookup_insert]; rfl
    · cases h
  have hcom0 : ∀ blk, committedBlock start.blocks σ'.writes σ.records blk =
      committedBlock start.blocks σ.writes σ.records blk := fun blk =>
    committedBlock_congr _ fun t' h => hw t' (by rintro rfl; exact HA.not_finished (.inl h))
  have hcom : ∀ blk, committedBlock start.blocks σ'.writes (σ.records ++ [r]) blk =
      (new !! blk).getD (committedBlock start.blocks σ.writes σ.records blk) := by
    intro blk
    rw [committedBlock_append]
    rcases hr with ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩
    · simp only [hwt rfl, hcom0]
    · simp only [hcom0]
      cases hc : new !! blk with
      | none => rfl
      | some c => exact (HA.before _ _ hc).2.1
  have hblk : ∀ blk b', endBlocks old σ.blocks !! blk = some b' →
      (∃ c b, old !! blk = some c ∧ σ.blocks !! blk = some b ∧ b' = ⟨b.versions, b.versions, none⟩) ∨
        (old !! blk = none ∧ σ.blocks !! blk = some b') := by
    intro blk b' h
    rw [lookup_endBlocks] at h
    split at h
    · rename_i hc
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inl ⟨c, b, hc, hb, rfl⟩
    · rename_i hc
      exact .inr ⟨by simpa using hc, h⟩
  rw [← hσ']
  constructor
  case recoverable =>
    intro blk b' hb'
    rw [hσ'] at hb'
    have hcongr : ∀ t', .commit t' ∈ σ.records → σ'.writes t' = σ.writes t' :=
      fun t' h => hw t' (by rintro rfl; exact HA.not_finished (.inl h))
    rw [show σ'.records = σ.records ++ [r] by rw [hσ']]
    rcases hblk _ _ hb' with ⟨c, b, hc, hb, rfl⟩ | ⟨hc, hb⟩
    · refine Recoverable.append (fun vs v rs h1 h2 h3 h4 =>
        (H.recoverable _ _ hb).congr hcongr vs v rs h1 ((H.flushed _ _ hb).trans h2) h3 h4) ?_
      intro vs v h1 h2
      have hv : b.versions = vs ++ [v] := h2.eq_of_length_le h1.length_le
      have hnc : (new !! blk).isSome := by rw [hdom]; simp [hc]
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hnc
      rw [hcom, hc', recoverBlock_finish hr' (H.onlyBy ht (by simp [hc])),
        hnew _ _ _ _ _ hc' hb hv]; rfl
    · refine ((H.recoverable _ _ hb).congr hcongr).append fun vs v h1 h2 => ?_
      have hnc : new !! blk = none := by
        have := hdom blk; rw [hc] at this; simpa using this
      rw [hcom, hnc, recoverBlock_finish_ne hr']
      · exact H.current hb h1 h2
      · intro u hu e
        have := HA.changed u ((HA.mem_update u).mp hu)
        rw [e, hc] at this; cases this
  case flushed =>
    intro blk b' hb'
    rw [hσ'] at hb'
    rcases hblk _ _ hb' with ⟨c, b, -, hb, rfl⟩ | ⟨-, hb⟩
    · exact List.prefix_rfl
    · exact H.flushed _ _ hb
  case length =>
    intro blk b' v hb' hv
    rw [hσ'] at hb'
    rcases hblk _ _ hb' with ⟨c, b, -, hb, rfl⟩ | ⟨-, hb⟩
    · exact H.length _ _ _ hb hv
    · exact H.length _ _ _ hb hv
  case log =>
    intro blk b' v hb' hv
    rw [hσ'] at hb' ⊢
    refine List.IsPrefix.trans ?_ (start.logWith_prefix (List.prefix_append σ.records [r]))
    rcases hblk _ _ hb' with ⟨c, b, -, hb, rfl⟩ | ⟨-, hb⟩
    · exact H.log _ _ _ hb hv
    · exact H.log _ _ _ hb hv
  case known =>
    rw [hσ']
    intro r' h
    have : ∃ t', r'.txnum = some t' ∧ (t' = t ∨ (σ.txs !! t').isSome) := by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨t', h1, h2⟩ := H.known r' h; exact ⟨t', h1, .inr h2⟩
      · rw [List.mem_singleton.mp h]; exact ⟨t, hrt, .inl rfl⟩
    obtain ⟨t', h1, h2⟩ := this
    refine ⟨t', h1, ?_⟩
    show ((GMap.insert _ _ _) !! t').isSome
    rw [GMap.lookup_insert_eq_iff]; split
    · rfl
    · rename_i e; exact h2.elim (fun h => absurd h.symm e) id
  case update =>
    rw [hσ']
    intro t' u h
    rcases List.mem_append.mp h with h | h
    · refine ⟨(H.update t' u h).1, ?_⟩
      show (endBlocks _ _ !! _).isSome
      rw [lookup_endBlocks]; split
      · rw [Option.isSome_map]; exact (H.update t' u h).2
      · exact (H.update t' u h).2
    · exact absurd (List.mem_singleton.mp h) (hnu t' u)
  case ended =>
    rw [hσ']
    intro rs1 t' u rs2 h
    rcases split_concat h with ⟨-, h0, -⟩ | ⟨rs2', rfl, h0⟩
    · exact absurd h0.symm (hnu t' u)
    · by_cases e : t' = t
      · subst e; exact .inr (Finished.append.mpr (.inr hfr))
      · rcases H.ended _ _ _ _ h0 with ⟨old, us, p, h⟩ | h
        · exact .inl ⟨old, us, p, (hins t' e).trans h⟩
        · exact .inr (Finished.append.mpr (.inl h))
  case active =>
    intro t' old' us' p' h
    have e : t' ≠ t := by
      rintro rfl
      rw [hσ'] at h
      have h := (GMap.lookup_insert _ _ _).symm.trans h
      rcases hr with ⟨-, rfl⟩ | ⟨-, rfl, -⟩ <;> cases h
    have h' : σ.txs !! t' = some (.active old' us' p') := by
      rw [hσ'] at h; exact (hins t' e).symm.trans h
    have hnot : ∀ blk, (old' !! blk).isSome → old !! blk = none := by
      intro blk h1
      cases hc : old !! blk with
      | none => rfl
      | some c => exact absurd (H.disjoint h' ht h1 (by simp [hc])) e
    refine (H.active _ _ _ _ h').step (.inr ⟨r, t, by rw [hσ'], hrt, Ne.symm e⟩) (fun blk h1 => ?_)
      fun blk h1 => ?_
    · rw [hσ']; show endBlocks _ _ !! _ = _
      rw [lookup_endBlocks, hnot blk h1]; rfl
    · have hnc : new !! blk = none := by
        have := hdom blk; rw [hnot blk h1] at this; simpa using this
      rw [show σ'.records = σ.records ++ [r] by rw [hσ'], hcom, hnc]; rfl
  case writer =>
    intro blk b' t' hb' hw'
    rw [hσ'] at hb' ⊢
    rcases hblk _ _ hb' with ⟨c, b, -, hb, rfl⟩ | ⟨hc, hb⟩
    · cases hw'
    · obtain ⟨old', us', p', h1, h2⟩ := H.writer _ _ _ hb hw'
      have e : t' ≠ t := by
        rintro rfl
        rw [ht] at h1; injection h1 with h1; injection h1 with h1; subst h1
        rw [hc] at h2; cases h2
      exact ⟨old', us', p', (hins t' e).trans h1, h2⟩
  case committed =>
    intro t' new' blk h hn
    have hsome : (σ.blocks !! blk).isSome := by
      by_cases e : t' = t
      · subst e
        have e : new' = new := by
          rw [hσ'] at h
          rcases hr with ⟨-, rfl⟩ | ⟨-, rfl, -⟩
          · simp only [GMap.lookup_insert, Option.some.injEq, TxState.committed.injEq] at h
            exact h.symm
          · simp only [GMap.lookup_insert, Option.some.injEq] at h; cases h
        rw [e, hdom] at hn
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hn
        obtain ⟨⟨b, hb, -⟩, -⟩ := HA.before _ _ hc
        rw [hb]; rfl
      · rw [hσ'] at h
        exact H.committed _ _ _ ((hins t' e).symm.trans h) hn
    rw [hσ']
    show (endBlocks old σ.blocks !! blk).isSome
    rw [lookup_endBlocks]
    split
    · simpa using hsome
    · exact hsome

/-- After `Recover`, there are no records, and the blocks are on disk. -/
theorem RecoveryState.Wf.init {start : Start} {blocks : GMap BlockId LoggedBlock}
    (h : ∀ blk b, blocks !! blk = some b → b.flushed = b.versions ∧ b.writer = none ∧
      (∃ vs v, b.versions = vs ++ [v] ∧ start.blocks !! blk = some v.contents) ∧
      ∀ v ∈ b.versions, v.contents.length = diskBlockSize ∧ v.log <+: start.log) :
    RecoveryState.Wf ⟨[], ∅, blocks⟩ start := by
  constructor
  case recoverable =>
    intro blk b hb vs v rs h1 h2 h3 _
    obtain ⟨hf, -, ⟨vs', v', hv, hc⟩, -⟩ := h blk b hb
    obtain rfl := List.prefix_nil.mp h3
    rw [hf] at h2
    have he := hv.symm.trans (h2.eq_of_length_le h1.length_le)
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp he
    simp [committedBlock, recoverBlock, hc]
  case flushed => exact fun blk b hb => (h blk b hb).1 ▸ List.prefix_rfl
  case length => exact fun blk b v hb hv => ((h blk b hb).2.2.2 v hv).1
  case log =>
    intro blk b v hb hv
    simpa [Start.logWith] using ((h blk b hb).2.2.2 v hv).2
  case known => exact fun r hr => by simp at hr
  case update => exact fun t u hr => by simp at hr
  case ended => exact fun rs1 t u rs2 hr => by simp at hr
  case active => exact fun t old us p ht => by simp at ht
  case writer => exact fun blk b t hb hw => by rw [(h blk b hb).2.1] at hw; cases hw
  case committed => exact fun t new blk ht _ => by simp at ht

/-- The blocks that the log has no changes of -/
theorem recoverBlock_unchanged {rs : List LogRecord} {blk : BlockId}
    (h : ∀ t u, .update t u ∈ rs → u.blk ≠ blk) (c : DiskBlock) : recoverBlock rs blk c = c := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ih := ih fun t u hu => h t u (List.mem_cons_of_mem _ hu)
    cases r <;> simp only [recoverBlock, ih]
    rename_i t u
    split
    · rfl
    · rw [Update.undo, ite_eq_right (h t u List.mem_cons_self)]

/-- A new block, which holds zeros on disk -/
theorem RecoveryState.Wf.newBlock {σ : RecoveryState} {start : Start} (H : σ.Wf start)
    {blk : BlockId} (hnew : σ.blocks !! blk = none) (hstart : start.blocks !! blk = none) :
    RecoveryState.Wf ⟨σ.records, σ.txs, σ.blocks.insert blk
      ⟨[.initial zeroBlock], [.initial zeroBlock], none⟩⟩ start := by
  have hblk : ∀ blk' b, (σ.blocks.insert blk ⟨[.initial zeroBlock], [.initial zeroBlock], none⟩) !!
      blk' = some b → (blk' = blk ∧ b = ⟨[.initial zeroBlock], [.initial zeroBlock], none⟩) ∨
        σ.blocks !! blk' = some b := by
    intro blk' b h
    rw [GMap.lookup_insert_eq_iff] at h
    split at h
    · rename_i e; exact .inl ⟨e.symm, (Option.some.inj h).symm⟩
    · exact .inr h
  have hold : ∀ blk', (σ.blocks !! blk').isSome →
      (σ.blocks.insert blk ⟨[.initial zeroBlock], [.initial zeroBlock], none⟩) !! blk' =
        σ.blocks !! blk' := fun blk' h => by
    rw [GMap.lookup_insert_eq_iff, ite_eq_right fun e => by subst e; rw [hnew] at h; cases h]
  constructor
  case recoverable =>
    intro blk' b hb
    rcases hblk _ _ hb with ⟨rfl, rfl⟩ | hb
    · intro vs v rs h1 h2 h3 _
      have he : vs ++ [v] = [] ++ [.initial zeroBlock] := h1.eq_of_length_le h2.length_le
      obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp he
      rw [recoverBlock_unchanged fun t u hu e => ?_, committedBlock_none fun t ht => ?_, hstart]
      · rfl
      · show σ.writes t !! blk' = none
        cases hc : σ.writes t !! blk' with
        | none => rfl
        | some c =>
          unfold RecoveryState.writes at hc
          cases htx : σ.txs !! t with
          | none => rw [htx] at hc; simp at hc
          | some s =>
            rw [htx] at hc
            cases s with
            | committed new =>
              have := H.committed _ _ blk' htx (by rw [show new !! blk' = some c from hc]; rfl)
              rw [hnew] at this; cases this
            | active _ _ _ | rolledBack => simp [TxState.writes] at hc
      · have := (H.update t u (h3.subset hu)).2
        rw [e, hnew] at this; cases this
    · exact H.recoverable _ _ hb
  case flushed =>
    intro blk' b hb
    rcases hblk _ _ hb with ⟨rfl, rfl⟩ | hb
    · exact List.prefix_rfl
    · exact H.flushed _ _ hb
  case length =>
    intro blk' b v hb hv
    rcases hblk _ _ hb with ⟨rfl, rfl⟩ | hb
    · rw [List.mem_singleton.mp hv]; exact List.length_replicate
    · exact H.length _ _ _ hb hv
  case log =>
    intro blk' b v hb hv
    rcases hblk _ _ hb with ⟨rfl, rfl⟩ | hb
    · rw [List.mem_singleton.mp hv]; exact List.nil_prefix
    · exact H.log _ _ _ hb hv
  case known => exact H.known
  case update =>
    exact fun t u hu => ⟨(H.update t u hu).1, by rw [hold _ (H.update t u hu).2]; exact (H.update t u hu).2⟩
  case ended => exact H.ended
  case active =>
    intro t old us p ht
    have HA := H.active _ _ _ _ ht
    refine HA.step (.inl rfl) (fun blk' h => hold _ ?_) fun _ _ => rfl
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨b, hb, -⟩, -⟩ := HA.before _ _ hc
    rw [hb]; rfl
  case writer =>
    intro blk' b t hb hw
    rcases hblk _ _ hb with ⟨rfl, rfl⟩ | hb
    · cases hw
    · exact H.writer _ _ _ hb hw
  case committed =>
    exact fun t new blk' h hn => by rw [hold _ (H.committed _ _ _ h hn)]; exact H.committed _ _ _ h hn

end

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
