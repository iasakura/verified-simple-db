/-
The records that the recovery manager writes to the log, and what `Recover` makes of a block: pure
definitions and facts.

A list of records is in the order in which they were appended: the last one is the newest.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgrBase

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.iasakura.verified_simple_db.simpledb.tx.recovery

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer

section
variable [GooseExts]

/-- A change of a block, as the log keeps it: `old` are the bytes at `offset` of the block `blk`
before the change. -/
@[ext] structure Update where
  blk : BlockId
  offset : w64
  old : List w8

/-- A record of the log. `t` is the number of the transaction that appended it. -/
inductive LogRecord where
  | checkpoint
  | start (t : w64)
  | commit (t : w64)
  | rollback (t : w64)
  | update (t : w64) (u : Update)

/-- The transaction that appended the record. -/
def LogRecord.txnum : LogRecord → Option w64
  | .checkpoint => none
  | .start t | .commit t | .rollback t | .update t _ => some t

/-- The bytes of a record in the log. -/
def LogRecord.encode : LogRecord → Record
  | .checkpoint => encodeInt (W64 0)
  | .start t => encodeInt (W64 1) ++ encodeInt t
  | .commit t => encodeInt (W64 2) ++ encodeInt t
  | .rollback t => encodeInt (W64 3) ++ encodeInt t
  | .update t u => encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number' ++
      encodeInt u.offset ++ (encodeInt (W64 u.old.length) ++ u.old)

/-- The bytes that the change `u` has overwritten are bytes of a block. -/
def Update.InBlock (u : Update) : Prop := uint.nat u.offset + u.old.length ≤ diskBlockSize

/-- The contents `c` of the block `blk` after the undo of the change `u`. -/
def Update.undo (u : Update) (blk : BlockId) (c : DiskBlock) : DiskBlock :=
  if u.blk = blk then updateBytes c (uint.nat u.offset) u.old else c

/-- The contents `c` of the block `blk` after the undo of the changes `us`, the last one first. -/
def undoAll (us : List Update) (blk : BlockId) (c : DiskBlock) : DiskBlock :=
  us.foldr (fun u c => u.undo blk c) c

/-- The transaction `t` has ended, according to the records `rs`. -/
def Finished (rs : List LogRecord) (t : w64) : Prop := .commit t ∈ rs ∨ .rollback t ∈ rs

instance (rs : List LogRecord) (t : w64) : Decidable (Finished rs t) := Classical.propDecidable _

/-- What `Recover` makes of the block `blk` with the contents `c`, if `rs` are the records of the log
after its last checkpoint: it undoes the changes of the transactions that have not ended, the last
change first. -/
def recoverBlock : List LogRecord → BlockId → DiskBlock → DiskBlock
  | [], _, c => c
  | .update t u :: rs, blk, c =>
    if Finished rs t then recoverBlock rs blk c else u.undo blk (recoverBlock rs blk c)
  | _ :: rs, blk, c => recoverBlock rs blk c

/-- The contents of the block `blk` after the transactions with a commit record in `rs`: `writes t`
are the blocks that the transaction `t` has changed, with their contents at its commit, and `start`
are the contents of the blocks before all transactions. A block that is not in `start` was added
later, with zeros. -/
def committedBlock (start : GMap BlockId DiskBlock) (writes : w64 → GMap BlockId DiskBlock)
    (rs : List LogRecord) (blk : BlockId) : DiskBlock :=
  rs.foldl (fun c r => match r with
    | .commit t => (writes t !! blk).getD c
    | _ => c) ((start !! blk).getD zeroBlock)

/-! ## Bytes -/

theorem updateBytes_getElem? {bs xs : List w8} {off : Nat} (h : off + xs.length ≤ bs.length)
    (p : Nat) : (updateBytes bs off xs)[p]? =
      if off ≤ p ∧ p < off + xs.length then xs[p - off]? else bs[p]? := by
  have ht : (bs.take off).length = off := by simp; omega
  unfold updateBytes
  by_cases h1 : p < off
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left h1,
      ite_eq_right (by omega)]
  · by_cases h2 : p < off + xs.length
    · rw [ite_eq_left ⟨by omega, h2⟩, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by omega), ht]
    · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp [ht]; omega

theorem Update.undo_length {u : Update} {blk : BlockId} {c : DiskBlock} (hu : u.InBlock)
    (hc : c.length = diskBlockSize) : (u.undo blk c).length = diskBlockSize := by
  unfold Update.undo; split
  · rw [updateBytes_length _ _ _ (by rw [hc]; exact hu), hc]
  · exact hc

/-- Each byte of `d` is the one of `c` or the one of `c'`. -/
def Mix (c c' d : DiskBlock) : Prop := ∀ p : Nat, d[p]? = c[p]? ∨ d[p]? = c'[p]?

/-- `c` and `c'` differ at most in the `len` bytes at `off`. -/
def EqOutside (off len : Nat) (c c' : DiskBlock) : Prop :=
  ∀ p : Nat, ¬(off ≤ p ∧ p < off + len) → c[p]? = c'[p]?

theorem Mix.undo {c c' d : DiskBlock} (h : Mix c c' d) {u : Update} (hu : u.InBlock) (blk : BlockId)
    (hc : c.length = diskBlockSize) (hc' : c'.length = diskBlockSize)
    (hd : d.length = diskBlockSize) : Mix (u.undo blk c) (u.undo blk c') (u.undo blk d) := by
  intro p
  unfold Update.undo
  split
  · unfold Update.InBlock at hu
    rw [updateBytes_getElem? (by omega), updateBytes_getElem? (by omega),
      updateBytes_getElem? (by omega)]
    split
    · exact .inl rfl
    · exact h p
  · exact h p

theorem EqOutside.undo {c c' : DiskBlock} {off len : Nat} (h : EqOutside off len c c') {u : Update}
    (hu : u.InBlock) (blk : BlockId) (hc : c.length = diskBlockSize)
    (hc' : c'.length = diskBlockSize) : EqOutside off len (u.undo blk c) (u.undo blk c') := by
  intro p hp
  unfold Update.undo
  split
  · unfold Update.InBlock at hu
    rw [updateBytes_getElem? (by omega), updateBytes_getElem? (by omega)]
    split
    · rfl
    · exact h p hp
  · exact h p hp

/-! ## `recoverBlock` -/

theorem Finished.append {rs rs' : List LogRecord} {t : w64} :
    Finished (rs ++ rs') t ↔ Finished rs t ∨ Finished rs' t := by
  simp only [Finished, List.mem_append]; grind

theorem recoverBlock_length {rs : List LogRecord} {blk : BlockId} {c : DiskBlock}
    (hu : ∀ t u, .update t u ∈ rs → u.InBlock) (hc : c.length = diskBlockSize) :
    (recoverBlock rs blk c).length = diskBlockSize := by
  induction rs with
  | nil => exact hc
  | cons r rs ih =>
    have ih := ih fun t u h => hu t u (List.mem_cons_of_mem _ h)
    cases r <;> simp only [recoverBlock] <;> try exact ih
    split
    · exact ih
    · exact Update.undo_length (hu _ _ List.mem_cons_self) ih

/-- A record that is neither an update nor the end of a transaction. -/
theorem recoverBlock_start (rs : List LogRecord) (t : w64) (blk : BlockId) (c : DiskBlock) :
    recoverBlock (rs ++ [.start t]) blk c = recoverBlock rs blk c := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp only [List.cons_append, recoverBlock, ih]
    have : ∀ t', Finished (rs ++ [.start t]) t' ↔ Finished rs t' := fun t' => by
      simp [Finished]
    simp only [this]

/-- The start of a transaction does not matter for `recoverBlock`. -/
theorem recoverBlock_skip_start (rs fs : List LogRecord) (t : w64) (blk : BlockId) (c : DiskBlock) :
    recoverBlock (rs ++ .start t :: fs) blk c = recoverBlock (rs ++ fs) blk c := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp only [List.cons_append, recoverBlock, ih]
    have : ∀ t', Finished (rs ++ .start t :: fs) t' ↔ Finished (rs ++ fs) t' := fun t' => by
      simp [Finished]
    simp only [this]

/-- The records `fs` are ends of transactions. -/
def Ends (fs : List LogRecord) : Prop := ∀ r ∈ fs, ∃ t, r = .commit t ∨ r = .rollback t

theorem recoverBlock_ends {fs : List LogRecord} (h : Ends fs) (blk : BlockId) (c : DiskBlock) :
    recoverBlock fs blk c = c := by
  induction fs with
  | nil => rfl
  | cons r fs ih =>
    obtain ⟨t, rfl | rfl⟩ := h _ List.mem_cons_self <;>
      exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- An update record of a transaction that has not ended: its change is undone first. -/
theorem recoverBlock_update (rs : List LogRecord) {fs : List LogRecord} (h : Ends fs) {t : w64}
    (u : Update) (ht : ¬ Finished fs t) (blk : BlockId) (c : DiskBlock) :
    recoverBlock (rs ++ .update t u :: fs) blk c = recoverBlock (rs ++ fs) blk (u.undo blk c) := by
  induction rs with
  | nil => simp only [List.nil_append, recoverBlock, ite_eq_right ht, recoverBlock_ends h]
  | cons r rs ih =>
    cases r <;> simp only [List.cons_append, recoverBlock, ih]
    have : ∀ t', Finished (rs ++ .update t u :: fs) t' ↔ Finished (rs ++ fs) t' := fun t' => by
      simp [Finished]
    simp only [this]

/-- An update record of a transaction that has ended: its change is not undone. -/
theorem recoverBlock_update_finished (rs : List LogRecord) {fs : List LogRecord} {t : w64}
    (u : Update) (ht : Finished fs t) (blk : BlockId) (c : DiskBlock) :
    recoverBlock (rs ++ .update t u :: fs) blk c = recoverBlock (rs ++ fs) blk c := by
  induction rs with
  | nil => simp only [List.nil_append, recoverBlock, ite_eq_left ht]
  | cons r rs ih =>
    cases r <;> simp only [List.cons_append, recoverBlock, ih]
    have : ∀ t', Finished (rs ++ .update t u :: fs) t' ↔ Finished (rs ++ fs) t' := fun t' => by
      simp [Finished]
    simp only [this]

/-- If the contents `c` and `c'` recover to the same contents, so does what has each byte from one
of them. -/
theorem recoverBlock_mix {rs : List LogRecord} {blk : BlockId} {c c' d : DiskBlock}
    (hu : ∀ t u, .update t u ∈ rs → u.InBlock) (hc : c.length = diskBlockSize)
    (hc' : c'.length = diskBlockSize) (hd : d.length = diskBlockSize) (h : Mix c c' d)
    (heq : recoverBlock rs blk c = recoverBlock rs blk c') :
    recoverBlock rs blk d = recoverBlock rs blk c := by
  have key : Mix (recoverBlock rs blk c) (recoverBlock rs blk c') (recoverBlock rs blk d) := by
    clear heq
    induction rs with
    | nil => exact h
    | cons r rs ih =>
      have hu' : ∀ t u, .update t u ∈ rs → u.InBlock :=
        fun t u h => hu t u (List.mem_cons_of_mem _ h)
      have ih := ih hu'
      cases r <;> simp only [recoverBlock] <;> try exact ih
      split
      · exact ih
      · exact ih.undo (hu _ _ List.mem_cons_self) _ (recoverBlock_length hu' hc)
          (recoverBlock_length hu' hc') (recoverBlock_length hu' hd)
  rw [← heq] at key
  exact List.ext_getElem? fun p => (key p).elim id id

/-- The bytes that an update record of a transaction that has not ended keeps do not matter for
`recoverBlock`. -/
theorem recoverBlock_covered {rs : List LogRecord} {t : w64} {u : Update} {c c' : DiskBlock}
    (hu : ∀ t u, .update t u ∈ rs → u.InBlock) (hmem : .update t u ∈ rs) (ht : ¬ Finished rs t)
    (hc : c.length = diskBlockSize) (hc' : c'.length = diskBlockSize)
    (h : EqOutside (uint.nat u.offset) u.old.length c c') :
    recoverBlock rs u.blk c = recoverBlock rs u.blk c' := by
  have out : ∀ rs : List LogRecord, (∀ t u, .update t u ∈ rs → u.InBlock) →
      EqOutside (uint.nat u.offset) u.old.length (recoverBlock rs u.blk c)
        (recoverBlock rs u.blk c') := by
    intro rs hu
    induction rs with
    | nil => exact h
    | cons r rs ih =>
      have hu' : ∀ t u, .update t u ∈ rs → u.InBlock :=
        fun t u h => hu t u (List.mem_cons_of_mem _ h)
      have ih := ih hu'
      cases r <;> simp only [recoverBlock] <;> try exact ih
      split
      · exact ih
      · exact ih.undo (hu _ _ List.mem_cons_self) _ (recoverBlock_length hu' hc)
          (recoverBlock_length hu' hc')
  induction rs with
  | nil => simp at hmem
  | cons r rs ih =>
    have hu' : ∀ t u, .update t u ∈ rs → u.InBlock :=
      fun t u h => hu t u (List.mem_cons_of_mem _ h)
    have ht' : ¬ Finished rs t := fun h => ht (h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp only [recoverBlock, ite_eq_right ht', Update.undo, ite_true]
      have hb : u.InBlock := hu _ _ List.mem_cons_self
      unfold Update.InBlock at hb
      refine List.ext_getElem? fun p => ?_
      rw [updateBytes_getElem? (by rw [recoverBlock_length hu' hc]; exact hb),
        updateBytes_getElem? (by rw [recoverBlock_length hu' hc']; exact hb)]
      split
      · rfl
      · rename_i hp; exact out rs hu' p hp
    · have ih := ih hu' hmem ht'
      cases r <;> simp only [recoverBlock, ih]

/-- Every change of `blk` in the records `rs` is one of the transaction `t`, or one of a transaction
that has ended since. -/
def OnlyBy (rs : List LogRecord) (blk : BlockId) (t : w64) : Prop :=
  ∀ rs1 t' u rs2, rs = rs1 ++ .update t' u :: rs2 → u.blk = blk → t' = t ∨ Finished rs2 t'

theorem OnlyBy.tail {r : LogRecord} {rs : List LogRecord} {blk : BlockId} {t : w64}
    (h : OnlyBy (r :: rs) blk t) : OnlyBy rs blk t :=
  fun rs1 t' u rs2 e => h (r :: rs1) t' u rs2 (by rw [e]; rfl)

/-- The end `r` of the transaction `t` -/
theorem recoverBlock_finish {rs : List LogRecord} {blk : BlockId} {t : w64} {r : LogRecord}
    (hr : r = .commit t ∨ r = .rollback t) (h : OnlyBy rs blk t) (c : DiskBlock) :
    recoverBlock (rs ++ [r]) blk c = c := by
  have hf : Finished [r] t := by rcases hr with rfl | rfl <;> simp [Finished]
  induction rs with
  | nil => exact recoverBlock_ends (by simpa [Ends] using ⟨t, hr⟩) _ _
  | cons r' rs ih =>
    have ih := ih h.tail
    cases r' <;> simp only [List.cons_append, recoverBlock] <;> try exact ih
    rename_i t' u
    split
    · exact ih
    · rename_i hn
      rw [ih, Update.undo]
      split
      · rename_i hb
        refine absurd (Finished.append.mpr ?_) hn
        rcases h [] t' u rs rfl hb with rfl | h
        · exact .inr hf
        · exact .inl h
      · rfl

/-- The end of a transaction that has not changed `blk` -/
theorem recoverBlock_finish_ne {rs : List LogRecord} {blk : BlockId} {t : w64} {r : LogRecord}
    (hr : r = .commit t ∨ r = .rollback t) (h : ∀ u, .update t u ∈ rs → u.blk ≠ blk)
    (c : DiskBlock) : recoverBlock (rs ++ [r]) blk c = recoverBlock rs blk c := by
  induction rs with
  | nil => exact recoverBlock_ends (by simpa [Ends] using ⟨t, hr⟩) _ _
  | cons r' rs ih =>
    have ih' := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases r' <;> simp only [List.cons_append, recoverBlock] <;> try exact ih'
    rename_i t' u
    by_cases e : t' = t
    · subst e
      have hb := h u List.mem_cons_self
      simp only [Update.undo, ite_eq_right hb, ite_self, ih']
    · have : Finished (rs ++ [r]) t' ↔ Finished rs t' := by
        rcases hr with rfl | rfl <;> simp [Finished, e]
      simp only [this, ih']

/-- The changes of the transaction `t` in the records `rs`. -/
def updatesOf (t : w64) (rs : List LogRecord) : List Update :=
  rs.filterMap fun
    | .update t' u => if t' = t then some u else none
    | _ => none

/-- If only the transaction `t`, which has not ended, has changes of `blk` to undo, `Recover` undoes
its changes. -/
theorem recoverBlock_active {rs : List LogRecord} {blk : BlockId} {t : w64} (h : OnlyBy rs blk t)
    (ht : ¬ Finished rs t) (c : DiskBlock) :
    recoverBlock rs blk c = undoAll (updatesOf t rs) blk c := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ht' : ¬ Finished rs t :=
      fun h => ht (h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    have ih := ih h.tail ht'
    cases r <;> simp only [recoverBlock] <;> try exact ih
    rename_i t' u
    by_cases e : t' = t
    · subst e
      rw [ite_eq_right ht', ih]; simp [updatesOf, undoAll]
    · have hu : updatesOf t (.update t' u :: rs) = updatesOf t rs := by simp [updatesOf, e]
      rw [hu, ih]
      split
      · rfl
      · rename_i hn
        rw [Update.undo, ite_eq_right]
        intro hb
        rcases h [] t' u rs rfl hb with h | h
        · exact e h
        · exact hn h

/-- The last record of the transaction `t`, if its records are its start and the changes `us`. -/
theorem filter_concat {rs : List LogRecord} {r : LogRecord} {t : w64} {us : List Update}
    (h : (rs ++ [r]).filter (fun r => r.txnum = some t) = .start t :: us.map (.update t))
    (hr : r.txnum = some t) :
    (us = [] ∧ r = .start t) ∨ ∃ us' u, us = us' ++ [u] ∧ r = .update t u ∧
      rs.filter (fun r => r.txnum = some t) = .start t :: us'.map (.update t) := by
  rw [List.filter_append, List.filter_cons_of_pos (by simp [hr]), List.filter_nil] at h
  rcases List.eq_nil_or_concat us with rfl | ⟨us', u, rfl⟩
  · exact .inl ⟨rfl, (List.append_singleton_inj.mp (h.trans (List.nil_append _).symm)).2⟩
  · rw [List.concat_eq_append, List.map_append, ← List.cons_append] at h
    have h := List.append_singleton_inj.mp h
    exact .inr ⟨us', u, List.concat_eq_append, h.2, h.1⟩

/-! ## `committedBlock` -/

theorem committedBlock_append (start : GMap BlockId DiskBlock)
    (writes : w64 → GMap BlockId DiskBlock) (rs : List LogRecord) (r : LogRecord) (blk : BlockId) :
    committedBlock start writes (rs ++ [r]) blk = match r with
      | .commit t => (writes t !! blk).getD (committedBlock start writes rs blk)
      | _ => committedBlock start writes rs blk := by
  cases r <;> simp [committedBlock]

/-- A block that no transaction has changed for good -/
theorem committedBlock_none {start : GMap BlockId DiskBlock}
    {writes : w64 → GMap BlockId DiskBlock} {rs : List LogRecord} {blk : BlockId}
    (h : ∀ t, .commit t ∈ rs → writes t !! blk = none) :
    committedBlock start writes rs blk = (start !! blk).getD zeroBlock := by
  unfold committedBlock
  generalize (start !! blk).getD zeroBlock = c
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    have ih := fun c => ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) c
    cases r <;> simp only [List.foldl_cons, ih]
    rw [h _ List.mem_cons_self]; rfl

/-- Only the blocks of the transactions with a commit record matter. -/
theorem committedBlock_congr {start : GMap BlockId DiskBlock}
    {writes writes' : w64 → GMap BlockId DiskBlock} {rs : List LogRecord} (blk : BlockId)
    (h : ∀ t, .commit t ∈ rs → writes' t = writes t) :
    committedBlock start writes' rs blk = committedBlock start writes rs blk := by
  unfold committedBlock
  generalize (start !! blk).getD zeroBlock = c
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    have ih := fun c => ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) c
    cases r <;> simp only [List.foldl_cons, ih]
    rw [h _ List.mem_cons_self]

end

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
