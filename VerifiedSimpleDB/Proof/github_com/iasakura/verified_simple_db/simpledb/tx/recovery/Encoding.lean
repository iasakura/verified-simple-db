/-
The bytes of a record in the log determine the record.
-/
module

public import Perennial.Proof.ProofPrelude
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

/-- The kind of the record, as the Go code writes it. -/
def LogRecord.op : LogRecord → w64
  | .checkpoint => W64 0
  | .start _ => W64 1
  | .commit _ => W64 2
  | .rollback _ => W64 3
  | .update _ _ => W64 4

/-- The record fits in a block of the log, with its length and the boundary. -/
def LogRecord.Fits (r : LogRecord) : Prop := r.encode.length + 16 ≤ diskBlockSize

/-- The position of the block number in an update record. -/
def Update.pos (u : Update) : Nat := 24 + u.blk.Filename'.length

theorem LogRecord.encode_update_length (t : w64) (u : Update) :
    (LogRecord.update t u).encode.length = 48 + u.blk.Filename'.length + u.old.length := by
  simp only [LogRecord.encode, List.length_append, encodeInt_length]; omega

theorem LogRecord.fits_update {t : w64} {u : Update} :
    (LogRecord.update t u).Fits ↔ 64 + u.blk.Filename'.length + u.old.length ≤ diskBlockSize := by
  unfold LogRecord.Fits
  rw [LogRecord.encode_update_length]; omega

theorem LogRecord.fits_of_ne {r : LogRecord} (h : ∀ t u, r ≠ .update t u) : r.Fits := by
  unfold LogRecord.Fits
  cases r with
  | update t u => exact absurd rfl (h t u)
  | _ => simp only [LogRecord.encode, List.length_append, encodeInt_length]; decide

theorem intAt_append {bs a rest : List w8} {off : Nat} {n : w64} (h : bs = a ++ encodeInt n ++ rest)
    (hoff : a.length = off) : intAt bs off = n := by
  subst h hoff
  have := subslice_append_mid a (encodeInt n) rest
  rw [encodeInt_length] at this
  rw [intAt, this, decodeInt_encodeInt]

theorem bytesAt_append {bs a xs rest : List w8} {off : Nat}
    (h : bs = a ++ (encodeInt (W64 xs.length) ++ xs) ++ rest) (hoff : a.length = off)
    (hlen : xs.length < 2 ^ 64) : bytesAt bs off = xs := by
  have h1 : intAt bs off = W64 xs.length :=
    intAt_append (a := a) (rest := xs ++ rest) (by rw [h]; simp) hoff
  have h2 := subslice_append_mid (a ++ encodeInt (W64 xs.length)) xs rest
  rw [List.length_append, encodeInt_length, hoff] at h2
  rw [bytesAt, h1, show uint.nat (W64 xs.length) = xs.length by word, h,
    ← List.append_assoc, h2]

/-- Bytes that are written at the start of the zero bytes of a new page -/
theorem updateBytes_zeros (a xs : List w8) {n off : Nat} (h : a.length = off) :
    updateBytes (a ++ List.replicate n (W8 0)) off xs =
      a ++ xs ++ List.replicate (n - xs.length) (W8 0) := by
  subst h
  simp [updateBytes, List.drop_append]

theorem rangeAt_zero {bs xs : List w8} {n : Nat} (h : bs = xs) (hn : xs.length = n) :
    rangeAt bs 0 n = xs := by
  subst h hn
  simp [rangeAt, subslice]

theorem LogRecord.intAt_op (r : LogRecord) : intAt r.encode 0 = r.op := by
  have key : ∀ (n : w64) (rest : List w8), intAt (encodeInt n ++ rest) 0 = n := fun n rest =>
    intAt_append (a := []) (rest := rest) rfl rfl
  cases r with
  | checkpoint => simpa [LogRecord.encode, LogRecord.op] using key (W64 0) []
  | _ => simp only [LogRecord.encode, LogRecord.op, List.append_assoc, key]

theorem LogRecord.intAt_txnum {r : LogRecord} {t : w64} (h : r.txnum = some t) :
    intAt r.encode 8 = t := by
  have key : ∀ (n t : w64) (rest : List w8), intAt (encodeInt n ++ (encodeInt t ++ rest)) 8 = t :=
    fun n t rest => intAt_append (a := encodeInt n) (rest := rest) (by rw [List.append_assoc])
      (encodeInt_length _)
  cases r <;> simp only [LogRecord.txnum, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [LogRecord.encode, List.append_assoc]
  case update => exact key _ _ _
  all_goals simpa using key _ _ []

theorem Update.bytesAt_filename {t : w64} {u : Update} (h : (LogRecord.update t u).Fits) :
    bytesAt (LogRecord.update t u).encode 16 = u.blk.Filename' := by
  have := LogRecord.fits_update.mp h
  exact bytesAt_append (a := encodeInt (W64 4) ++ encodeInt t)
    (rest := encodeInt u.blk.Number' ++ encodeInt u.offset ++ (encodeInt (W64 u.old.length) ++ u.old))
    (by simp only [LogRecord.encode, List.append_assoc])
    (by simp only [List.length_append, encodeInt_length])
    (by unfold diskBlockSize at this; omega)

theorem Update.intAt_number (t : w64) (u : Update) :
    intAt (LogRecord.update t u).encode u.pos = u.blk.Number' :=
  intAt_append (a := encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename'))
    (rest := encodeInt u.offset ++ (encodeInt (W64 u.old.length) ++ u.old))
    (by simp only [LogRecord.encode, List.append_assoc])
    (by simp only [List.length_append, encodeInt_length, Update.pos]; omega)

theorem Update.intAt_offset (t : w64) (u : Update) :
    intAt (LogRecord.update t u).encode (u.pos + 8) = u.offset :=
  intAt_append (a := encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number')
    (rest := encodeInt (W64 u.old.length) ++ u.old)
    (by simp only [LogRecord.encode, List.append_assoc])
    (by simp only [List.length_append, encodeInt_length, Update.pos]; omega)

theorem Update.bytesAt_old {t : w64} {u : Update} (h : (LogRecord.update t u).Fits) :
    bytesAt (LogRecord.update t u).encode (u.pos + 16) = u.old := by
  have := LogRecord.fits_update.mp h
  exact bytesAt_append (a := encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number' ++
      encodeInt u.offset) (rest := [])
    (by simp only [LogRecord.encode, List.append_assoc, List.append_nil])
    (by simp only [List.length_append, encodeInt_length, Update.pos]; omega)
    (by unfold diskBlockSize at this; omega)

/-- The integers in front of the strings of an update record are their lengths. -/
theorem Update.intAt_filename {t : w64} {u : Update} :
    intAt (LogRecord.update t u).encode 16 = W64 u.blk.Filename'.length :=
  intAt_append (a := encodeInt (W64 4) ++ encodeInt t)
    (rest := u.blk.Filename' ++ encodeInt u.blk.Number' ++ encodeInt u.offset ++
      (encodeInt (W64 u.old.length) ++ u.old))
    (by simp only [LogRecord.encode, List.append_assoc])
    (by simp only [List.length_append, encodeInt_length])

theorem Update.intAt_old {t : w64} {u : Update} :
    intAt (LogRecord.update t u).encode (u.pos + 16) = W64 u.old.length :=
  intAt_append (a := encodeInt (W64 4) ++ encodeInt t ++
      (encodeInt (W64 u.blk.Filename'.length) ++ u.blk.Filename') ++ encodeInt u.blk.Number' ++
      encodeInt u.offset) (rest := u.old)
    (by simp only [LogRecord.encode, List.append_assoc])
    (by simp only [List.length_append, encodeInt_length, Update.pos]; omega)

/-- The bytes determine the record. -/
theorem LogRecord.encode_inj {r r' : LogRecord} (h : r.Fits) (h' : r'.Fits)
    (e : r.encode = r'.encode) : r = r' := by
  have hop : r.op = r'.op := by rw [← r.intAt_op, ← r'.intAt_op, e]
  have ht : ∀ t t', r.txnum = some t → r'.txnum = some t' → t = t' := fun t t' h1 h2 => by
    rw [← LogRecord.intAt_txnum h1, ← LogRecord.intAt_txnum h2, e]
  cases r with
  | update t u =>
    cases r' with
    | update t' u' =>
      obtain rfl := ht t t' rfl rfl
      have h1 : u.blk.Filename' = u'.blk.Filename' := by
        rw [← Update.bytesAt_filename h, ← Update.bytesAt_filename h', e]
      have hp : u.pos = u'.pos := by rw [Update.pos, h1]; rfl
      have h2 : u.blk.Number' = u'.blk.Number' := by
        rw [← Update.intAt_number t u, ← Update.intAt_number t u', e, hp]
      have h3 : u.offset = u'.offset := by
        rw [← Update.intAt_offset t u, ← Update.intAt_offset t u', e, hp]
      have h4 : u.old = u'.old := by
        rw [← Update.bytesAt_old h, ← Update.bytesAt_old h', e, hp]
      rw [Update.ext (blockId_ext h1 (congrArg uint.nat h2)) h3 h4]
    | _ => exact absurd hop (by simp only [LogRecord.op]; decide)
  | checkpoint =>
    cases r' <;> first | rfl | exact absurd hop (by simp only [LogRecord.op]; decide)
  | start t | commit t | rollback t =>
    cases r' <;> first
      | exact absurd hop (by simp only [LogRecord.op]; decide)
      | rw [ht _ _ rfl rfl]

/-- A record whose bytes are in the log is one of its records. -/
theorem encode_mem {rs : List LogRecord} (h : ∀ r ∈ rs, r.Fits) {r : LogRecord} (hr : r.Fits)
    (hm : r.encode ∈ rs.map LogRecord.encode) : r ∈ rs := by
  obtain ⟨r', h1, h2⟩ := List.mem_map.mp hm
  rw [← LogRecord.encode_inj (h r' h1) hr h2]; exact h1

end

end github_com.iasakura.verified_simple_db.simpledb.tx.recovery

end Perennial
