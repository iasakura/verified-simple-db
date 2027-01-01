/-
Shared definitions of the proofs of
`github.com/iasakura/verified-simple-db/simpledb/buffer`: the package's `isPkgInit`, the
versions of a block, and the state of a buffer manager.
-/
module

public import Perennial.Proof.time.Base
public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.buffer
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.iasakura.verified_simple_db.simpledb.buffer

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log

/-- What a block holds after a change of it. -/
@[ext] structure BlockVersion where
  contents : DiskBlock
  /-- The transaction that made the change. -/
  tx : w64
  /-- The records that must be in the log on disk before `contents` is on disk. -/
  log : List Record

/-- The versions of one block, the newest last. -/
abbrev BlockHistory := List BlockVersion

/-- The version of a block that no transaction has changed yet. -/
def BlockVersion.initial (b : DiskBlock) : BlockVersion := ⟨b, W64 0, []⟩

section state
variable [GooseExts]

/-- A block that was written to disk, with its versions at that time. The last of them is what
was written. -/
abbrev FlushedBlock := BlockId × BlockHistory

/-- The contents of the block `blk` of the directory `dir`, if the files `d` have it. -/
def blockOnDisk (dir : GoString) (d : DiskState) (blk : BlockId) : Option DiskBlock :=
  (d (filePath dir blk.Filename'))[uint.nat blk.Number']?

/-- The files of the buffer manager: those of the directory `dir` but the log file. -/
def dataFile (dir logfile : GoString) (f : GoString) : Prop :=
  inDir dir f ∧ f ≠ filePath dir logfile

/-- A buffer. -/
structure BufferState where
  ptr : Loc
  /-- The block that the buffer is assigned to. -/
  blk : Option BlockId
  page : DiskBlock
  pins : Nat
  txnum : w64
  lsn : w64
  /-- The records of the log up to `lsn`. -/
  log : List Record

/-- A new buffer. -/
def BufferState.empty (b : Loc) : BufferState :=
  ⟨b, none, List.replicate diskBlockSize (W8 0), 0, W64 0, W64 0, []⟩

/-- What the mutex of a buffer manager protects. -/
structure BufferMgrState where
  bufs : List BufferState
  /-- The versions of every block. -/
  blocks : GMap BlockId BlockHistory
  /-- The blocks written to disk, the last one written last. -/
  flushed : List FlushedBlock

/-- The buffer `s` is assigned to the block `blk`, whose versions are `h`. -/
structure BufferState.Holds (s : BufferState) (blk : BlockId) (h : BlockHistory)
    (flushed : List FlushedBlock) : Prop where
  /-- The page is the last version. If the buffer is modified, `txnum` made this version. -/
  page : ∃ vs v, h = vs ++ [v] ∧ s.page = v.contents ∧ (s.txnum ≠ W64 0 → v.tx = s.txnum)
  /-- If the buffer is modified, the records that a version needs in the log are up to `lsn`,
  or the version was written to disk before. -/
  log : s.txnum ≠ W64 0 → ∀ v ∈ h, v.log <+: s.log ∨ ∃ h', (blk, h') ∈ flushed ∧ v ∈ h'

/-- What was written to disk of a block was one of its versions, which come after the others. -/
def Written (flushed : List FlushedBlock) (blocks : GMap BlockId BlockHistory) : Prop :=
  ∀ blk h, (blk, h) ∈ flushed → ∃ h', blocks !! blk = some h' ∧ h <+: h'

structure BufferMgrState.Wf (σ : BufferMgrState) : Prop where
  holds : ∀ (i : Nat) s blk, σ.bufs[i]? = some s → s.blk = some blk →
    ∃ h, σ.blocks !! blk = some h ∧ s.Holds blk h σ.flushed
  /-- A buffer without a block is neither pinned nor modified. -/
  unassigned : ∀ (i : Nat) s, σ.bufs[i]? = some s → s.blk = none →
    s.pins = 0 ∧ s.txnum = W64 0
  /-- A block has at most one buffer. -/
  unique : ∀ (i j : Nat) s t blk, σ.bufs[i]? = some s → σ.bufs[j]? = some t →
    s.blk = some blk → t.blk = some blk → i = j
  /-- The last version of a block is on disk, or in a modified buffer. -/
  current : ∀ blk h, σ.blocks !! blk = some h → (blk, h) ∈ σ.flushed ∨
    ∃ (i : Nat) (s : BufferState), σ.bufs[i]? = some s ∧ s.blk = some blk ∧ s.txnum ≠ W64 0
  flushed : Written σ.flushed σ.blocks
  /-- Every block was on disk from the start. -/
  written : ∀ blk h, σ.blocks !! blk = some h → ∃ h', (blk, h') ∈ σ.flushed
  length : ∀ blk h v, σ.blocks !! blk = some h → v ∈ h → v.contents.length = diskBlockSize
  page_length : ∀ (i : Nat) s, σ.bufs[i]? = some s → s.page.length = diskBlockSize
  pins : ∀ (i : Nat) s, σ.bufs[i]? = some s → s.pins < 2 ^ 64
  /-- `lsn` counts from the last write of the page. -/
  lsn : ∀ (i : Nat) s, σ.bufs[i]? = some s → s.txnum = W64 0 → s.lsn = W64 0

/-- Every block of `flushed` is a block of the files `d`, and what the disk holds is the last
version that was written, which is after all the others that were. -/
def OnDisk (dir logfile : GoString) (d : DiskState) (flushed : List FlushedBlock) : Prop :=
  ∀ blk h, (blk, h) ∈ flushed → dataFile dir logfile (filePath dir blk.Filename') ∧
    ∃ vs v, (blk, vs ++ [v]) ∈ flushed ∧ blockOnDisk dir d blk = some v.contents ∧
      ∀ h', (blk, h') ∈ flushed → h' <+: vs ++ [v]

/-- The files of `sizes` are files of the buffer manager, with these numbers of blocks. -/
def SizesOnDisk (dir logfile : GoString) (d : DiskState) (sizes : GMap GoString Nat) : Prop :=
  ∀ f n, sizes !! f = some n → dataFile dir logfile (filePath dir f) ∧ (d (filePath dir f)).length = n

theorem Written.change {flushed : List FlushedBlock} {blocks : GMap BlockId BlockHistory}
    (H : Written flushed blocks) {blk : BlockId} {h : BlockHistory} (hh : blocks !! blk = some h)
    (v : BlockVersion) : Written flushed (blocks.insert blk (h ++ [v])) := fun blk' h' hf => by
  obtain ⟨h1, hh1, hp⟩ := H _ _ hf
  rw [GMap.lookup_insert_eq_iff]
  split
  · rename_i e; subst e
    obtain rfl := Option.some.inj (hh.symm.trans hh1)
    exact ⟨_, rfl, hp.trans (List.prefix_append _ _)⟩
  · exact ⟨h1, hh1, hp⟩

/-! ## The operations on the state -/

/-- The buffer `s` after a write of its page to disk. -/
def BufferState.clean (s : BufferState) : BufferState :=
  { s with txnum := W64 0, lsn := W64 0, log := [] }

/-- The buffer `s` after a change by the transaction `t`, with the LSN `lsn`: `lsn` stands for
the records `rs`. -/
def BufferState.modify (s : BufferState) (b : DiskBlock) (t lsn : w64) (rs : List Record) :
    BufferState :=
  { s with
    page := b, txnum := t
    lsn := if uint.nat s.lsn < uint.nat lsn then lsn else s.lsn
    log := if uint.nat s.lsn < uint.nat lsn ∨ s.txnum = W64 0 then rs else s.log }

/-- The number of buffers that are not pinned. -/
def BufferMgrState.available (σ : BufferMgrState) : Nat := σ.bufs.countP (·.pins = 0)

/-- The state after the page of the buffer `s`, at `i`, was written to disk, if it was modified.
`fl` are the writes to disk so far. -/
def BufferMgrState.flush (σ : BufferMgrState) (i : Nat) (s : BufferState)
    (fl : List FlushedBlock) : BufferMgrState :=
  { σ with bufs := σ.bufs.set i s.clean, flushed := fl }

/-- The state after the buffer `s` replaced the one at `i`. -/
def BufferMgrState.setBuffer (σ : BufferMgrState) (i : Nat) (s : BufferState) :
    BufferMgrState :=
  { σ with bufs := σ.bufs.set i s }

/-- The state after a change of `blk`, in the buffer `s` at `i`. -/
def BufferMgrState.modify (σ : BufferMgrState) (i : Nat) (s : BufferState) (blk : BlockId)
    (h : BlockHistory) (b : DiskBlock) (t lsn : w64) (rs : List Record) : BufferMgrState :=
  { σ with
    bufs := σ.bufs.set i (s.modify b t lsn rs)
    blocks := σ.blocks.insert blk (h ++ [⟨b, t, rs⟩]) }

/-! ## The operations keep the state well-formed -/

theorem getElem?_set_some {α : Type _} {l : List α} {i j : Nat} {a x : α}
    (h : (l.set i a)[j]? = some x) : (j = i ∧ x = a) ∨ (j ≠ i ∧ l[j]? = some x) := by
  grind

theorem BufferState.Holds.mono {s : BufferState} {blk : BlockId} {h : BlockHistory}
    {fl fl' : List FlushedBlock} (H : s.Holds blk h fl) (hfl : ∀ x ∈ fl, x ∈ fl') :
    s.Holds blk h fl' :=
  ⟨H.page, fun ht v hv => (H.log ht v hv).imp id fun ⟨h', h1, h2⟩ => ⟨h', hfl _ h1, h2⟩⟩

theorem BufferMgrState.Wf.flush {σ : BufferMgrState} (H : σ.Wf) {i : Nat} {s : BufferState}
    {fl : List FlushedBlock} (hi : σ.bufs[i]? = some s) (hsub : ∀ x ∈ σ.flushed, x ∈ fl)
    (hnew : ∀ blk h, (blk, h) ∈ fl → (blk, h) ∈ σ.flushed ∨ σ.blocks !! blk = some h)
    (hcur : ∀ blk h, s.txnum ≠ W64 0 → s.blk = some blk → σ.blocks !! blk = some h →
      (blk, h) ∈ fl) : (σ.flush i s fl).Wf := by
  have key : ∀ (j : Nat) (t : BufferState), (σ.bufs.set i s.clean)[j]? = some t →
      ∃ t' : BufferState, σ.bufs[j]? = some t' ∧ (t = t' ∨ t = t'.clean) := fun j t hj => by
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact ⟨s, hi, .inr rfl⟩
    · exact ⟨t, hj, .inl rfl⟩
  constructor
  case holds =>
    intro j t blk hj hb
    obtain ⟨t', hj', rfl | rfl⟩ := key _ _ hj
    · obtain ⟨h, hh, Hs⟩ := H.holds _ _ _ hj' hb
      exact ⟨h, hh, Hs.mono hsub⟩
    · obtain ⟨h, hh, Hs⟩ := H.holds _ t' _ hj' hb
      obtain ⟨vs, v, hv, hp, -⟩ := Hs.page
      exact ⟨h, hh, ⟨vs, v, hv, hp, fun h => absurd rfl h⟩, fun h => absurd rfl h⟩
  case unassigned =>
    intro j t hj hb
    obtain ⟨t', hj', rfl | rfl⟩ := key _ _ hj
    · exact H.unassigned _ _ hj' hb
    · exact ⟨(H.unassigned _ t' hj' hb).1, rfl⟩
  case unique =>
    intro j k t u blk hj hk ht hu
    obtain ⟨t', hj', rfl | rfl⟩ := key _ _ hj <;> obtain ⟨u', hk', rfl | rfl⟩ := key _ _ hk <;>
      exact H.unique _ _ _ _ blk hj' hk' ht hu
  case current =>
    intro blk h hh
    rcases H.current _ _ hh with hf | ⟨j, t, hj, ht, htx⟩
    · exact .inl (hsub _ hf)
    · by_cases e : j = i
      · subst e
        obtain rfl : s = t := Option.some.inj (hi.symm.trans hj)
        exact .inl (hcur _ _ htx ht hh)
      · exact .inr ⟨j, t, by simp [BufferMgrState.flush, Ne.symm e, hj], ht, htx⟩
  case flushed =>
    intro blk h hf
    rcases hnew _ _ hf with hf | hh
    · exact H.flushed _ _ hf
    · exact ⟨h, hh, List.prefix_rfl⟩
  case written => exact fun blk h hh => (H.written blk h hh).imp fun _ hf => hsub _ hf
  case length => exact H.length
  case page_length =>
    intro j t hj
    obtain ⟨t', hj', rfl | rfl⟩ := key _ _ hj
    · exact H.page_length _ _ hj'
    · exact H.page_length _ t' hj'
  case pins =>
    intro j t hj
    obtain ⟨t', hj', rfl | rfl⟩ := key _ _ hj
    · exact H.pins _ _ hj'
    · exact H.pins _ t' hj'
  case lsn =>
    intro j t hj ht
    obtain ⟨t', hj', rfl | rfl⟩ := key _ _ hj
    · exact H.lsn _ _ hj' ht
    · rfl

/-- The number of pins of a buffer with a block can change. -/
theorem BufferMgrState.Wf.setPins {σ : BufferMgrState} (H : σ.Wf) {i : Nat} {s : BufferState}
    {blk : BlockId} (n : Nat) (hi : σ.bufs[i]? = some s) (hb : s.blk = some blk)
    (hn : n < 2 ^ 64) : (σ.setBuffer i { s with pins := n }).Wf := by
  have key : ∀ {j : Nat} {t : BufferState}, (σ.bufs.set i { s with pins := n })[j]? = some t →
      ∃ t' : BufferState, σ.bufs[j]? = some t' ∧ (t = t' ∨ t = { t' with pins := n } ∧ t'.blk = some blk) :=
    fun hj => by
      rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · exact ⟨s, hi, .inr ⟨rfl, hb⟩⟩
      · exact ⟨_, hj, .inl rfl⟩
  constructor
  case holds =>
    intro j t blk' hj ht
    obtain ⟨t', hj', rfl | ⟨rfl, -⟩⟩ := key hj
    · exact H.holds _ _ _ hj' ht
    · obtain ⟨h, hh, Hs⟩ := H.holds _ _ _ hj' ht
      exact ⟨h, hh, Hs.page, Hs.log⟩
  case unassigned =>
    intro j t hj ht
    obtain ⟨t', hj', rfl | ⟨rfl, hb'⟩⟩ := key hj
    · exact H.unassigned _ _ hj' ht
    · exact absurd (hb'.symm.trans ht) (by simp)
  case unique =>
    intro j k t u blk' hj hk ht hu
    obtain ⟨t', hj', rfl | ⟨rfl, -⟩⟩ := key hj <;> obtain ⟨u', hk', rfl | ⟨rfl, -⟩⟩ := key hk <;>
      exact H.unique _ _ _ _ blk' hj' hk' ht hu
  case current =>
    intro blk' h hh
    rcases H.current _ _ hh with hf | ⟨j, t, hj, ht, htx⟩
    · exact .inl hf
    · refine .inr ⟨j, if j = i then { t with pins := n } else t, ?_, ?_, ?_⟩
      · by_cases e : j = i
        · subst e
          obtain rfl : s = t := Option.some.inj (hi.symm.trans hj)
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp [BufferMgrState.setBuffer, this]
        · simp [BufferMgrState.setBuffer, e, Ne.symm e, hj]
      · split <;> exact ht
      · split <;> exact htx
  case flushed => exact H.flushed
  case written => exact H.written
  case length => exact H.length
  case page_length =>
    intro j t hj
    obtain ⟨t', hj', rfl | ⟨rfl, -⟩⟩ := key hj
    · exact H.page_length _ _ hj'
    · exact H.page_length _ t' hj'
  case pins =>
    intro j t hj
    obtain ⟨t', hj', rfl | ⟨rfl, -⟩⟩ := key hj
    · exact H.pins _ _ hj'
    · exact hn
  case lsn =>
    intro j t hj ht
    obtain ⟨t', hj', rfl | ⟨rfl, -⟩⟩ := key hj
    · exact H.lsn _ _ hj' ht
    · exact H.lsn _ t' hj' ht

/-- The buffer `s`, which is not modified, can go to a block `blk` that has no buffer, if its
page is the last version of `blk`. -/
theorem BufferMgrState.Wf.assign {σ : BufferMgrState} (H : σ.Wf) {i : Nat} {s : BufferState}
    {blk : BlockId} {vs : BlockHistory} {v : BlockVersion} (hi : σ.bufs[i]? = some s)
    (htx : s.txnum = W64 0) (hnew : ∀ (j : Nat) t, σ.bufs[j]? = some t → t.blk ≠ some blk)
    (hh : σ.blocks !! blk = some (vs ++ [v])) :
    (σ.setBuffer i { s with blk := some blk, page := v.contents }).Wf := by
  have hlen := H.length _ _ v hh (by simp)
  constructor
  case holds =>
    intro j t blk' hj ht
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · obtain rfl : blk = blk' := Option.some.inj ht
      exact ⟨_, hh, ⟨vs, v, rfl, rfl, fun h => absurd htx h⟩, fun h => absurd htx h⟩
    · exact H.holds _ _ _ hj ht
  case unassigned =>
    intro j t hj ht
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact absurd ht (by simp)
    · exact H.unassigned _ _ hj ht
  case unique =>
    intro j k t u blk' hj hk ht hu
    rcases getElem?_set_some hj with ⟨e1, rfl⟩ | ⟨-, hj'⟩ <;>
      rcases getElem?_set_some hk with ⟨e2, rfl⟩ | ⟨-, hk'⟩
    · exact e1.trans e2.symm
    · exact absurd (hu.trans ht.symm) (hnew _ _ hk')
    · exact absurd (ht.trans hu.symm) (hnew _ _ hj')
    · exact H.unique _ _ _ _ blk' hj' hk' ht hu
  case current =>
    intro blk' h hh'
    rcases H.current _ _ hh' with hf | ⟨j, t, hj, ht, htx'⟩
    · exact .inl hf
    · have hne : j ≠ i := by
        rintro rfl
        obtain rfl : s = t := Option.some.inj (hi.symm.trans hj)
        exact htx' htx
      exact .inr ⟨j, t, by simp [BufferMgrState.setBuffer, hne.symm, hj], ht, htx'⟩
  case flushed => exact H.flushed
  case written => exact H.written
  case length => exact H.length
  case page_length =>
    intro j t hj
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact hlen
    · exact H.page_length _ _ hj
  case pins =>
    intro j t hj
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact H.pins _ s hi
    · exact H.pins _ _ hj
  case lsn =>
    intro j t hj ht
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact H.lsn _ s hi htx
    · exact H.lsn _ _ hj ht

theorem BufferMgrState.Wf.modify {σ : BufferMgrState} (H : σ.Wf) {i : Nat} {s : BufferState}
    {blk : BlockId} {h : BlockHistory} {b : DiskBlock} {t lsn : w64} {rs : List Record}
    (hi : σ.bufs[i]? = some s) (hb : s.blk = some blk) (hh : σ.blocks !! blk = some h)
    (hlen : b.length = diskBlockSize) (ht0 : t ≠ W64 0)
    (hlog : s.txnum ≠ W64 0 → if uint.nat s.lsn < uint.nat lsn then s.log <+: rs else rs <+: s.log) :
    (σ.modify i s blk h b t lsn rs).Wf := by
  have hblocks : ∀ blk', (σ.modify i s blk h b t lsn rs).blocks !! blk' =
      if blk = blk' then some (h ++ [⟨b, t, rs⟩]) else σ.blocks !! blk' := fun blk' => by
    simp [BufferMgrState.modify, GMap.lookup_insert_eq_iff]
  constructor
  case holds =>
    intro j u blk' hj hu
    rw [hblocks]
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hu)
      rw [ite_eq_left rfl]
      refine ⟨_, rfl, ⟨h, _, rfl, rfl, fun _ => rfl⟩, fun _ v hv => ?_⟩
      obtain ⟨h', hh', Hs⟩ := H.holds _ _ _ hi hb
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans hh')
      by_cases h0 : s.txnum = W64 0
      · -- the versions before are on disk
        have hl : (s.modify b t lsn rs).log = rs := by simp [BufferState.modify, h0]
        rw [hl]
        rcases List.mem_append.mp hv with hv | hv
        · refine .inr ⟨h, ?_, hv⟩
          rcases H.current _ _ hh with hf | ⟨k, u, hk, hu', htx⟩
          · exact hf
          · obtain rfl := H.unique _ _ _ _ _ hi hk hb hu'
            obtain rfl : s = u := Option.some.inj (hi.symm.trans hk)
            exact absurd h0 htx
        · exact .inl (by rw [List.mem_singleton.mp hv]; exact List.prefix_rfl)
      · have hl : (s.modify b t lsn rs).log = if uint.nat s.lsn < uint.nat lsn then rs else s.log := by
          simp only [BufferState.modify, h0, or_false]
        have hlog := hlog h0
        rw [hl]
        rcases List.mem_append.mp hv with hv | hv
        · refine (Hs.log h0 v hv).imp (fun hp => ?_) id
          split at hlog
          · rename_i hc; rw [ite_eq_left hc]; exact hp.trans hlog
          · rename_i hc; rw [ite_eq_right hc]; exact hp
        · rw [List.mem_singleton.mp hv]
          left
          split at hlog
          · rename_i hc; rw [ite_eq_left hc]; exact List.prefix_rfl
          · rename_i hc; rw [ite_eq_right hc]; exact hlog
    · rw [ite_eq_right fun (e : blk = blk') => hne (H.unique _ _ _ _ _ hj hi hu (e ▸ hb))]
      exact H.holds _ _ _ hj hu
  case unassigned =>
    intro j u hj hu
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact absurd (hb.symm.trans hu) (by simp)
    · exact H.unassigned _ _ hj hu
  case unique =>
    intro j k u w blk' hj hk hu hw
    have key : ∀ (j : Nat) (u : BufferState), (σ.bufs.set i (s.modify b t lsn rs))[j]? = some u →
        ∃ u' : BufferState, σ.bufs[j]? = some u' ∧ u'.blk = u.blk := fun j u hj => by
      rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · exact ⟨s, hi, rfl⟩
      · exact ⟨u, hj, rfl⟩
    obtain ⟨u', hj', e1⟩ := key _ _ hj
    obtain ⟨w', hk', e2⟩ := key _ _ hk
    exact H.unique _ _ _ _ blk' hj' hk' (e1.trans hu) (e2.trans hw)
  case current =>
    intro blk' h' hh'
    rw [hblocks] at hh'
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    split at hh'
    · rename_i e
      exact .inr ⟨i, s.modify b t lsn rs, by simp [BufferMgrState.modify, hil],
        e ▸ hb, ht0⟩
    · rename_i e
      rcases H.current _ _ hh' with hf | ⟨j, u, hj, hu, htx⟩
      · exact .inl hf
      · have hne : j ≠ i := by
          rintro rfl
          obtain rfl : s = u := Option.some.inj (hi.symm.trans hj)
          exact e (Option.some.inj (hb.symm.trans hu))
        exact .inr ⟨j, u, by simp [BufferMgrState.modify, hne.symm, hj], hu, htx⟩
  case flushed =>
    intro blk' h' hf
    obtain ⟨h'', hh'', hp⟩ := H.flushed _ _ hf
    rw [hblocks]
    split
    · rename_i e; subst e
      obtain rfl : h = h'' := Option.some.inj (hh.symm.trans hh'')
      exact ⟨_, rfl, hp.trans (List.prefix_append _ _)⟩
    · exact ⟨h'', hh'', hp⟩
  case written =>
    intro blk' h' hh'
    rw [hblocks] at hh'
    split at hh'
    · rename_i e; exact e ▸ H.written _ _ hh
    · exact H.written _ _ hh'
  case length =>
    intro blk' h' v hh' hv
    rw [hblocks] at hh'
    split at hh'
    · obtain rfl := Option.some.inj hh'
      rcases List.mem_append.mp hv with hv | hv
      · exact H.length _ _ _ hh hv
      · rw [List.mem_singleton.mp hv]; exact hlen
    · exact H.length _ _ _ hh' hv
  case page_length =>
    intro j u hj
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact hlen
    · exact H.page_length _ _ hj
  case pins =>
    intro j u hj
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact H.pins _ s hi
    · exact H.pins _ _ hj
  case lsn =>
    intro j u hj hu
    rcases getElem?_set_some hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
    · exact absurd hu ht0
    · exact H.lsn _ _ hj hu

/-! ## The disk -/

theorem filePath_inj {dir f f' : GoString} (h : filePath dir f = filePath dir f') : f = f' :=
  List.append_cancel_left h

/-- The disk after a write of the block `blk`. -/
theorem blockOnDisk_write {dir : GoString} {d : DiskState} {blk : BlockId} {b0 : DiskBlock}
    (b : DiskBlock) (h : blockOnDisk dir d blk = some b0) (blk' : BlockId) :
    blockOnDisk dir (setFile d (filePath dir blk.Filename')
        (writeBlock (d (filePath dir blk.Filename')) (uint.nat blk.Number') b)) blk' =
      if blk = blk' then some b else blockOnDisk dir d blk' := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rw [writeBlock_eq_set b hlt]
  unfold blockOnDisk setFile
  by_cases e : blk = blk'
  · subst e; simp [hlt]
  · rw [ite_eq_right e]
    by_cases ef : filePath dir blk.Filename' = filePath dir blk'.Filename'
    · rw [ite_eq_left ef, ← ef, List.getElem?_set_ne fun en => e (blockId_ext (filePath_inj ef) en)]
    · rw [ite_eq_right ef]

theorem OnDisk.write {dir logfile : GoString} {d : DiskState} {flushed : List FlushedBlock}
    (H : OnDisk dir logfile d flushed) {blk : BlockId} {h0 vs : BlockHistory} {v : BlockVersion}
    (h : (blk, h0) ∈ flushed) (hp : ∀ h', (blk, h') ∈ flushed → h' <+: vs ++ [v]) :
    OnDisk dir logfile (setFile d (filePath dir blk.Filename')
        (writeBlock (d (filePath dir blk.Filename')) (uint.nat blk.Number') v.contents))
      (flushed ++ [(blk, vs ++ [v])]) := by
  obtain ⟨hD, vs0, v0, -, hb0, -⟩ := H _ _ h
  intro blk' h' hf
  rw [blockOnDisk_write _ hb0]
  by_cases e : blk = blk'
  · subst e
    refine ⟨hD, vs, v, by simp, ite_eq_left rfl, fun h'' hf' => ?_⟩
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact hp _ hf'
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hf'); exact List.prefix_rfl
  · have old : ∀ {h''}, (blk', h'') ∈ flushed ++ [(blk, vs ++ [v])] → (blk', h'') ∈ flushed :=
      fun hf' => (List.mem_append.mp hf').resolve_right fun hf' =>
        e (Prod.mk.inj (List.mem_singleton.mp hf')).1.symm
    obtain ⟨hD', vs', v', hf', hb', hl'⟩ := H _ _ (old hf)
    exact ⟨hD', vs', v', List.mem_append_left _ hf', (ite_eq_right e).trans hb', fun _ h => hl' _ (old h)⟩

theorem SizesOnDisk.write {dir logfile : GoString} {d : DiskState} {sizes : GMap GoString Nat}
    (H : SizesOnDisk dir logfile d sizes) {blk : BlockId} {b0 : DiskBlock} (b : DiskBlock)
    (h : blockOnDisk dir d blk = some b0) :
    SizesOnDisk dir logfile (setFile d (filePath dir blk.Filename')
      (writeBlock (d (filePath dir blk.Filename')) (uint.nat blk.Number') b)) sizes := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  intro f n hf
  refine ⟨(H _ _ hf).1, ?_⟩
  rw [← (H _ _ hf).2, writeBlock_eq_set b hlt]
  unfold setFile
  split
  · rename_i e; rw [← e, List.length_set]
  · rfl

/-- The disk after the file `f` got the block `b` at its end. -/
theorem blockOnDisk_append {dir : GoString} {d : DiskState} {blk : BlockId} (b : DiskBlock)
    (h : uint.nat blk.Number' = (d (filePath dir blk.Filename')).length) (blk' : BlockId) :
    blockOnDisk dir (setFile d (filePath dir blk.Filename') (d (filePath dir blk.Filename') ++ [b]))
      blk' = if blk = blk' then some b else blockOnDisk dir d blk' := by
  unfold blockOnDisk setFile
  by_cases e : blk = blk'
  · subst e; simp [h]
  · rw [ite_eq_right e]
    by_cases ef : filePath dir blk.Filename' = filePath dir blk'.Filename'
    · rw [ite_eq_left ef, ← ef, List.getElem?_append]
      split
      · rfl
      · rename_i hge
        have : uint.nat blk.Number' ≠ uint.nat blk'.Number' := fun en =>
          e (blockId_ext (filePath_inj ef) en)
        have hl : [b].length = 1 := rfl
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [ite_eq_right ef]

/-- A new block is not one of those that were written. -/
theorem OnDisk.fresh {dir logfile : GoString} {d : DiskState} {flushed : List FlushedBlock}
    (H : OnDisk dir logfile d flushed) {blk : BlockId}
    (h : uint.nat blk.Number' = (d (filePath dir blk.Filename')).length) {h' : BlockHistory} :
    (blk, h') ∉ flushed := fun hf => by
  obtain ⟨-, vs, v, -, hb, -⟩ := H _ _ hf
  have := (List.getElem?_eq_some_iff.mp hb).1
  omega

theorem OnDisk.append {dir logfile : GoString} {d : DiskState} {flushed : List FlushedBlock}
    (H : OnDisk dir logfile d flushed) {blk : BlockId} (b : DiskBlock)
    (hD : dataFile dir logfile (filePath dir blk.Filename'))
    (h : uint.nat blk.Number' = (d (filePath dir blk.Filename')).length) :
    OnDisk dir logfile
      (setFile d (filePath dir blk.Filename') (d (filePath dir blk.Filename') ++ [b]))
      (flushed ++ [(blk, [.initial b])]) := by
  intro blk' h' hf
  rw [blockOnDisk_append b h]
  by_cases e : blk = blk'
  · subst e
    refine ⟨hD, [], .initial b, by simp, ite_eq_left rfl, fun h'' hf' => ?_⟩
    rcases List.mem_append.mp hf' with hf' | hf'
    · exact absurd hf' (H.fresh h)
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hf'); exact List.prefix_rfl
  · have old : ∀ {h''}, (blk', h'') ∈ flushed ++ [(blk, [.initial b])] → (blk', h'') ∈ flushed :=
      fun hf' => (List.mem_append.mp hf').resolve_right fun hf' =>
        e (Prod.mk.inj (List.mem_singleton.mp hf')).1.symm
    obtain ⟨hD', vs', v', hf', hb', hl'⟩ := H _ _ (old hf)
    exact ⟨hD', vs', v', List.mem_append_left _ hf', (ite_eq_right e).trans hb', fun _ h => hl' _ (old h)⟩

theorem SizesOnDisk.append {dir logfile : GoString} {d : DiskState} {sizes : GMap GoString Nat}
    (H : SizesOnDisk dir logfile d sizes) {f : GoString} (b : DiskBlock)
    (hD : dataFile dir logfile (filePath dir f)) :
    SizesOnDisk dir logfile (setFile d (filePath dir f) (d (filePath dir f) ++ [b]))
      (sizes.insert f ((d (filePath dir f)).length + 1)) := by
  intro f' n hf
  rw [GMap.lookup_insert_eq_iff] at hf
  unfold setFile
  split at hf
  · rename_i e; subst e
    obtain rfl := Option.some.inj hf
    exact ⟨hD, by simp⟩
  · rename_i e
    rw [ite_eq_right fun e' => e (filePath_inj e')]
    exact H _ _ hf

/-- The state after the new block `blk`, which holds `b`, was written to disk. -/
def BufferMgrState.append (σ : BufferMgrState) (blk : BlockId) (b : DiskBlock) : BufferMgrState :=
  { σ with
    blocks := σ.blocks.insert blk [.initial b]
    flushed := σ.flushed ++ [(blk, [.initial b])] }

theorem BufferMgrState.Wf.append {σ : BufferMgrState} (H : σ.Wf) {blk : BlockId} {b : DiskBlock}
    (hb : b.length = diskBlockSize) (hnew : σ.blocks !! blk = none) : (σ.append blk b).Wf := by
  have hblocks : ∀ blk' h, σ.blocks !! blk' = some h → (σ.append blk b).blocks !! blk' = some h :=
    fun blk' h hh => by
      unfold BufferMgrState.append
      rw [GMap.lookup_insert_eq_iff, ite_eq_right fun e => by subst e; rw [hnew] at hh; cases hh]
      exact hh
  have hcases : ∀ blk' h, (σ.append blk b).blocks !! blk' = some h →
      (blk' = blk ∧ h = [.initial b]) ∨ σ.blocks !! blk' = some h := fun blk' h hh => by
    unfold BufferMgrState.append at hh
    rw [GMap.lookup_insert_eq_iff] at hh
    split at hh
    · rename_i e; exact .inl ⟨e.symm, (Option.some.inj hh).symm⟩
    · exact .inr hh
  have hfl : ∀ x ∈ σ.flushed, x ∈ (σ.append blk b).flushed := fun _ h => List.mem_append_left _ h
  have hself : (blk, [BlockVersion.initial b]) ∈ (σ.append blk b).flushed :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  constructor
  case holds =>
    intro i s blk' hi hs
    obtain ⟨h, hh, Hs⟩ := H.holds _ _ _ hi hs
    exact ⟨h, hblocks _ _ hh, Hs.mono hfl⟩
  case unassigned => exact H.unassigned
  case unique => exact H.unique
  case current =>
    intro blk' h hh
    rcases hcases _ _ hh with ⟨rfl, rfl⟩ | hh
    · exact .inl hself
    · exact (H.current _ _ hh).imp (hfl _) id
  case flushed =>
    intro blk' h hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨h', hh, hp⟩ := H.flushed _ _ hf
      exact ⟨h', hblocks _ _ hh, hp⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hf)
      exact ⟨_, GMap.lookup_insert _ _ _, List.prefix_rfl⟩
  case written =>
    intro blk' h hh
    rcases hcases _ _ hh with ⟨rfl, rfl⟩ | hh
    · exact ⟨_, hself⟩
    · exact (H.written _ _ hh).imp fun _ => hfl _
  case length =>
    intro blk' h v hh hv
    rcases hcases _ _ hh with ⟨rfl, rfl⟩ | hh
    · rw [List.mem_singleton.mp hv]; exact hb
    · exact H.length _ _ _ hh hv
  case page_length => exact H.page_length
  case pins => exact H.pins
  case lsn => exact H.lsn

/-- The number of buffers without pins, after the buffer at `i` changed. -/
theorem available_set {σ : BufferMgrState} {i : Nat} {s : BufferState} (s' : BufferState)
    (hi : σ.bufs[i]? = some s) :
    (σ.bufs.set i s').countP (·.pins = 0) + (if s.pins = 0 then 1 else 0) =
      σ.available + if s'.pins = 0 then 1 else 0 := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hpos : σ.bufs[i].pins = 0 → 0 < σ.bufs.countP (·.pins = 0) := fun h =>
    List.countP_pos_iff.mpr ⟨_, List.getElem_mem hlt, by simpa using h⟩
  unfold BufferMgrState.available
  rw [List.countP_set hlt]
  by_cases h : σ.bufs[i].pins = 0 <;> by_cases h' : s'.pins = 0 <;> simp [h, h']
  · have := hpos h; omega
  · have := hpos h; omega

theorem set_self {α : Type _} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    l.set i a = l := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hlt

/-- A block without a modified buffer has its last version on disk. -/
theorem BufferMgrState.Wf.read {σ : BufferMgrState} (H : σ.Wf) {dir logfile : GoString}
    {d : DiskState} (Hd : OnDisk dir logfile d σ.flushed) {blk : BlockId} {h : BlockHistory}
    (hf : (blk, h) ∈ σ.flushed)
    (hnew : ∀ (j : Nat) t, σ.bufs[j]? = some t → t.blk = some blk → t.txnum = W64 0) :
    dataFile dir logfile (filePath dir blk.Filename') ∧
    ∃ vs v, σ.blocks !! blk = some (vs ++ [v]) ∧ blockOnDisk dir d blk = some v.contents := by
  obtain ⟨hD, vs, v, hv, hb, hl⟩ := Hd _ _ hf
  obtain ⟨h', hh', hp⟩ := H.flushed _ _ hv
  rcases H.current _ _ hh' with hf' | ⟨j, t, hj, ht, htx⟩
  · obtain rfl := hp.eq_of_length_le (hl _ hf').length_le
    exact ⟨hD, vs, v, hh', hb⟩
  · exact absurd (hnew _ _ hj ht) htx

end state

/-! ## Countable types, for the ghost state -/

instance : Pos.Countable BlockVersion :=
  .ofInjective (fun v => Pos.Countable.encode (v.contents, v.tx, v.log)) fun a b h => by
    have h := Pos.encode_inj h
    simp only [Prod.mk.injEq] at h
    exact BlockVersion.ext h.1 h.2.1 h.2.2

/-! ## Initialization of the package -/

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer :=
  build_get_is_pkg_init_wf

end init

end github_com.iasakura.verified_simple_db.simpledb.buffer

end Perennial
