/-
Shared definitions of the proofs of `github.com/iasakura/verified-simple-db/simpledb/log`:
the package's `isPkgInit`, and which records a block of the log file, and the whole file,
hold.

A list of records is in the order in which they were appended: the last one is the newest.
-/
module

public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.log
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.iasakura.verified_simple_db.simpledb.log

open github_com.iasakura.verified_simple_db.simpledb.file

/-- A record of the log. To the log manager it is any bytes. -/
abbrev Record := List w8

/-- The records of one block, the newest last. -/
abbrev BlockRecords := List Record

/-- A record as `Page.SetBytes` stores it: its length, then its bytes. -/
def encodeRecord (r : Record) : List w8 := encodeInt (W64 r.length) ++ r

/-- The records `rs` as a block stores them: the newest first. -/
def encodeRecords (rs : BlockRecords) : List w8 := (rs.reverse.map encodeRecord).flatten

/-- What the Go function `boundary` returns for a block with the contents `pg`: the integer
at offset 0 or, if it is 0, the size of a block. -/
def boundaryOf (pg : DiskBlock) (blocksize : w64) : w64 :=
  if intAt pg 0 = W64 0 then blocksize else intAt pg 0

/-- The offset of the newest record of the block `pg` (the size of a block if there is
none). -/
def pageBoundary (pg : DiskBlock) : Nat := uint.nat (boundaryOf pg (W64 4096))

/-- The block `pg` holds the records `rs`, from its boundary to its end. -/
structure LogPage (pg : DiskBlock) (rs : BlockRecords) : Prop where
  length : pg.length = diskBlockSize
  boundary_ge : 8 ≤ pageBoundary pg
  boundary_le : pageBoundary pg ≤ diskBlockSize
  records : pg.drop (pageBoundary pg) = encodeRecords rs

/-- The blocks `fb` hold the records `full`, one list for each block, none of them empty. -/
def FullBlocks (fb : List DiskBlock) (full : List BlockRecords) : Prop :=
  fb.length = full.length ∧
  ∀ (i : Nat) (pg : DiskBlock) (rs : BlockRecords),
    fb[i]? = some pg → full[i]? = some rs → LogPage pg rs ∧ rs ≠ []

/-- A log file with the blocks `bs` holds the records `recs`. The last block may be empty,
the others are not. -/
def LogFile (bs : DiskFile) (recs : List Record) : Prop :=
  (bs = [] ∧ recs = []) ∨
  ∃ fb cb full cur, bs = fb ++ [cb] ∧ recs = full.flatten ++ cur ∧
    FullBlocks fb full ∧ LogPage cb cur

/-! ## Encoding -/

theorem encodeRecord_length (r : Record) : (encodeRecord r).length = 8 + r.length := by
  simp [encodeRecord, encodeInt_length]

theorem encodeRecords_nil : encodeRecords [] = [] := rfl

theorem encodeRecords_append (rs : BlockRecords) (r : Record) :
    encodeRecords (rs ++ [r]) = encodeRecord r ++ encodeRecords rs := by
  simp [encodeRecords]

/-- A record takes at least 8 bytes. -/
theorem encodeRecords_length_ge (rs : BlockRecords) :
    8 * rs.length ≤ (encodeRecords rs).length := by
  have h : ∀ l : BlockRecords, 8 * l.length ≤ ((l.map encodeRecord).flatten).length := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        encodeRecord_length]
      omega
  simpa [encodeRecords] using h rs.reverse

theorem encodeRecords_eq_nil {rs : BlockRecords} (h : (encodeRecords rs).length = 0) :
    rs = [] := by
  have := encodeRecords_length_ge rs
  exact List.length_eq_zero_iff.mp (by omega)

/-! ## Reading a record -/

theorem intAt_of_drop {pg e rest : List w8} {pos : Nat} (n : w64) (he : e = encodeInt n)
    (h : pg.drop pos = e ++ rest) : intAt pg pos = n := by
  subst he
  have : subslice pos (pos + 8) pg = encodeInt n := by
    rw [subslice, List.drop_take, h, Nat.add_sub_cancel_left]
    exact List.take_left' (encodeInt_length n)
  rw [intAt, this, decodeInt_encodeInt]

/-- The record at the offset `pos`, where the records `rs ++ [r]` start: it is `r`, and the
records `rs` follow it. -/
theorem record_at {pg : DiskBlock} {pos : Nat} {rs : BlockRecords} {r : Record}
    (hlen : pg.length < 2 ^ 63) (h : pg.drop pos = encodeRecords (rs ++ [r])) :
    uint.nat (intAt pg pos) = r.length ∧ bytesAt pg pos = r ∧ pos + 8 + r.length ≤ pg.length ∧
      pg.drop (pos + 8 + r.length) = encodeRecords rs := by
  rw [encodeRecords_append, encodeRecord, List.append_assoc] at h
  have hl := congrArg List.length h
  simp only [List.length_drop, List.length_append, encodeInt_length] at hl
  have hi : intAt pg pos = W64 r.length := intAt_of_drop _ rfl h
  have hn : uint.nat (intAt pg pos) = r.length := by rw [hi]; word
  have hd : pg.drop (pos + 8) = r ++ encodeRecords rs := by
    rw [← List.drop_drop, h]; exact List.drop_left' (encodeInt_length _)
  refine ⟨hn, ?_, by omega, ?_⟩
  · rw [bytesAt, hn, subslice, List.drop_take, hd, Nat.add_sub_cancel_left]
    exact List.take_left' rfl
  · rw [← List.drop_drop, hd]; exact List.drop_left' rfl

/-! ## Blocks -/

theorem LogPage.encode_length {pg : DiskBlock} {rs : BlockRecords} (h : LogPage pg rs) :
    pageBoundary pg + (encodeRecords rs).length = diskBlockSize := by
  have := congrArg List.length h.records
  rw [List.length_drop, h.length] at this
  have := h.boundary_le
  omega

theorem LogPage.count {pg : DiskBlock} {rs : BlockRecords} (h : LogPage pg rs) :
    rs.length ≤ 511 := by
  have h1 := h.encode_length
  have h2 := encodeRecords_length_ge rs
  have h3 := h.boundary_ge
  unfold diskBlockSize at h1
  omega

theorem LogPage.boundary_of_nil {pg : DiskBlock} (h : LogPage pg []) :
    pageBoundary pg = diskBlockSize := by
  simpa [encodeRecords_nil] using h.encode_length

theorem boundaryOf_zero {pg : DiskBlock} (h : intAt pg 0 = W64 0) (n : w64) :
    boundaryOf pg n = n := by simp [boundaryOf, h]

theorem intAt_zeroBlock : intAt zeroBlock 0 = W64 0 := by
  have h : zeroBlock.drop 0 = encodeInt (W64 0) ++ List.replicate 4088 (W8 0) := by
    rw [List.drop_zero, show encodeInt (W64 0) = List.replicate 8 (W8 0) by decide]
    rw [List.replicate_append_replicate]; rfl
  exact intAt_of_drop _ rfl h

/-- The block that `FileMgr.Append` adds holds no records. -/
theorem LogPage.zero : LogPage zeroBlock [] := by
  have hb : pageBoundary zeroBlock = 4096 := by
    rw [pageBoundary, boundaryOf_zero intAt_zeroBlock]; decide
  have hl : zeroBlock.length = diskBlockSize := List.length_replicate
  refine ⟨hl, by omega, by rw [hb]; decide, ?_⟩
  rw [hb, encodeRecords_nil]
  exact List.drop_eq_nil_of_le (Nat.le_of_eq hl)

/-- The boundary of a block after `SetInt(0, n)`. -/
theorem pageBoundary_set {pg : DiskBlock} (n : w64) (hl : 8 ≤ pg.length) (hn : n ≠ W64 0) :
    pageBoundary (updateBytes pg 0 (encodeInt n)) = uint.nat n := by
  have := intAt_updateBytes pg [] 0 n (by simpa using hl)
  rw [List.append_nil] at this
  rw [pageBoundary, boundaryOf, this, ite_eq_right hn]

/-- `SetInt(0, BlockSize)` makes any block one without records. -/
theorem LogPage.reset {pg : DiskBlock} (h : pg.length = diskBlockSize) :
    LogPage (updateBytes pg 0 (encodeInt (W64 4096))) [] := by
  have hl : (updateBytes pg 0 (encodeInt (W64 4096))).length = diskBlockSize := by
    rw [updateBytes_length _ _ _ (by rw [encodeInt_length, h]; decide), h]
  have hb : pageBoundary (updateBytes pg 0 (encodeInt (W64 4096))) = 4096 := by
    rw [pageBoundary_set _ (by rw [h]; decide) (by decide)]; decide
  refine ⟨hl, by omega, by rw [hb]; decide, ?_⟩
  rw [hb, encodeRecords_nil]
  exact List.drop_eq_nil_of_le (Nat.le_of_eq hl)

theorem updateBytes_drop {pg xs : List w8} {off n : Nat} (h : off + xs.length ≤ n)
    (hl : n ≤ pg.length) : (updateBytes pg off xs).drop n = pg.drop n := by
  have ht : (pg.take off ++ xs).length = off + xs.length := by simp; omega
  rw [updateBytes, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ht,
    List.drop_drop]
  congr 1; omega

theorem updateBytes_drop_self {pg xs : List w8} {off : Nat} (h : off + xs.length ≤ pg.length) :
    (updateBytes pg off xs).drop off = xs ++ pg.drop (off + xs.length) := by
  have ht : (pg.take off).length = off := by simp; omega
  rw [updateBytes, List.append_assoc]
  exact List.drop_left' ht

/-- What `LogMgr.Append` does to the block: it stores the record `r` before the others, at
`pos`, and makes `pos` the boundary. -/
theorem LogPage.append {pg : DiskBlock} {rs : BlockRecords} (h : LogPage pg rs) (r : Record)
    (pos : w64) (hp : uint.nat pos + 8 + r.length = pageBoundary pg) (hp8 : 8 ≤ uint.nat pos) :
    LogPage (updateBytes (updateBytes pg (uint.nat pos) (encodeInt (W64 r.length) ++ r)) 0
      (encodeInt pos)) (rs ++ [r]) := by
  have hbl := h.boundary_le
  have hpl := h.length
  have he : (encodeInt (W64 (r.length : Int)) ++ r).length = 8 + r.length := encodeRecord_length r
  obtain ⟨pg1, h1⟩ : ∃ pg1, pg1 = updateBytes pg (uint.nat pos) (encodeInt (W64 r.length) ++ r) :=
    ⟨_, rfl⟩
  have hl1 : pg1.length = diskBlockSize := by
    rw [h1, updateBytes_length _ _ _ (by omega), hpl]
  have hb : pageBoundary (updateBytes pg1 0 (encodeInt pos)) = uint.nat pos :=
    pageBoundary_set pos (by rw [hl1]; decide) (by rintro rfl; revert hp8; decide)
  rw [← h1]
  refine ⟨?_, by omega, by omega, ?_⟩
  · rw [updateBytes_length _ _ _ (by rw [encodeInt_length, hl1]; decide), hl1]
  · rw [hb, updateBytes_drop (by rw [encodeInt_length]; omega) (by omega), h1,
      updateBytes_drop_self (by omega), he, encodeRecords_append, encodeRecord,
      show uint.nat pos + (8 + r.length) = pageBoundary pg by omega, h.records]

/-! ## The file -/

theorem FullBlocks.nil : FullBlocks [] [] := ⟨rfl, by simp⟩

theorem FullBlocks.append {fb : List DiskBlock} {full : List BlockRecords}
    (h : FullBlocks fb full) {pg : DiskBlock} {rs : BlockRecords} (hp : LogPage pg rs)
    (hr : rs ≠ []) : FullBlocks (fb ++ [pg]) (full ++ [rs]) := by
  refine ⟨by simp [h.1], fun i pg' rs' h1 h2 => ?_⟩
  by_cases hi : i < fb.length
  · rw [List.getElem?_append_left hi] at h1
    rw [List.getElem?_append_left (h.1 ▸ hi)] at h2
    exact h.2 i pg' rs' h1 h2
  · rw [List.getElem?_append_right (by omega)] at h1
    rw [List.getElem?_append_right (by have := h.1; omega), ← h.1] at h2
    have : i - fb.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp h1).1; simpa using this
    simp only [this, List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact ⟨hp, hr⟩

/-- The number of records in the blocks `fb`. -/
theorem FullBlocks.count {fb : List DiskBlock} {full : List BlockRecords}
    (h : FullBlocks fb full) : full.flatten.length ≤ 511 * fb.length := by
  have hall : ∀ rs ∈ full, rs.length ≤ 511 := by
    intro rs hrs
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hrs
    have hlt : i < fb.length := by have := (List.getElem?_eq_some_iff.mp hi).1; have := h.1; omega
    exact (h.2 i _ rs (List.getElem?_eq_getElem hlt) hi).1.count
  rw [h.1]
  clear h
  induction full with
  | nil => simp
  | cons rs full ih =>
    have h1 := hall rs List.mem_cons_self
    have h2 := ih fun rs' h' => hall rs' (List.mem_cons_of_mem _ h')
    simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

/-- The last record of nonempty lists of records is the last one of the last list. -/
theorem flatten_eq_append {full : List BlockRecords} {rs : List Record} {r : Record}
    (hne : ∀ l ∈ full, l ≠ []) (h : full.flatten = rs ++ [r]) :
    ∃ full' cur, full = full' ++ [cur ++ [r]] ∧ rs = full'.flatten ++ cur := by
  rcases List.eq_nil_or_concat full with rfl | ⟨full', l, rfl⟩
  · simp at h
  rcases List.eq_nil_or_concat l with rfl | ⟨cur, r', rfl⟩
  · exact absurd rfl (hne [] (by simp))
  simp only [List.concat_eq_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, ← List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  obtain rfl : r' = r := by simpa using h2
  exact ⟨full', cur, by simp, h1.symm⟩

theorem boundaryOf_nat (pg : DiskBlock) :
    uint.nat (boundaryOf pg (W64 diskBlockSize)) = pageBoundary pg := rfl

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.log :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.log :=
  build_get_is_pkg_init_wf

end wps

end github_com.iasakura.verified_simple_db.simpledb.log

end Perennial
