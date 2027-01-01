/-
Shared definitions of the proofs of `github.com/iasakura/verified-simple-db/simpledb/file`:
the package's `isPkgInit`, the contents of a page (`ownPage`), the encoding of an integer
in a page, and lemmas on slices of bytes.
-/
module

public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.file
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.disk.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.iasakura.verified_simple_db.simpledb.file

/-- The 8 bytes that store the integer `n` in a page: big-endian
(`binary.BigEndian.PutUint64`). -/
def encodeInt (n : w64) : List w8 := (u64Le n).reverse

/-- The integer stored in the 8 bytes `bs` (`binary.BigEndian.Uint64`). -/
def decodeInt (bs : List w8) : w64 := leToU64 bs.reverse

@[len] theorem encodeInt_length (n : w64) : (encodeInt n).length = 8 := by
  simp [encodeInt, u64Le_length]

theorem decodeInt_encodeInt (n : w64) : decodeInt (encodeInt n) = n := by
  simp [decodeInt, encodeInt, u64Le_to_word]

/-- `bs` with the bytes from position `off` on replaced by `xs`. -/
def updateBytes (bs : List w8) (off : Nat) (xs : List w8) : List w8 :=
  bs.take off ++ xs ++ bs.drop (off + xs.length)

/-- The integer stored at position `off` of the page contents `bs` (`GetInt`). -/
def intAt (bs : List w8) (off : Nat) : w64 := decodeInt (subslice off (off + 8) bs)

/-- The byte slice stored at position `off` of the page contents `bs` (`GetBytes`): the
integer at `off` is its length, and its bytes follow. -/
def bytesAt (bs : List w8) (off : Nat) : List w8 :=
  subslice (off + 8) (off + 8 + uint.nat (intAt bs off)) bs

/-- The `len` bytes at position `off` of the page contents `bs` (`GetRange`). -/
def rangeAt (bs : List w8) (off len : Nat) : List w8 := subslice off (off + len) bs

@[len] theorem rangeAt_length (bs : List w8) (off len : Nat) (h : off + len ≤ bs.length) :
    (rangeAt bs off len).length = len := by
  simp only [rangeAt, subslice, List.length_drop, List.length_take]; omega

theorem subslice_append_mid {A : Type} (a e r : List A) :
    subslice a.length (a.length + e.length) (a ++ e ++ r) = e := by
  simp [subslice, List.take_append]

theorem updateBytes_length (bs xs : List w8) (off : Nat) (h : off + xs.length ≤ bs.length) :
    (updateBytes bs off xs).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]; omega

/-- Reading the integer just written. -/
theorem intAt_updateBytes (bs rest : List w8) (off : Nat) (n : w64)
    (h : off + 8 + rest.length ≤ bs.length) :
    intAt (updateBytes bs off (encodeInt n ++ rest)) off = n := by
  have ht : (bs.take off).length = off := by simp; omega
  simp only [intAt, updateBytes]
  have := subslice_append_mid (bs.take off) (encodeInt n)
    (rest ++ bs.drop (off + (encodeInt n ++ rest).length))
  rw [ht, encodeInt_length] at this
  simp only [List.append_assoc] at this ⊢
  rw [this, decodeInt_encodeInt]

/-- Reading the byte slice just written. -/
theorem bytesAt_updateBytes (bs xs : List w8) (off : Nat)
    (h : off + 8 + xs.length ≤ bs.length) (hx : xs.length < 2 ^ 64) :
    bytesAt (updateBytes bs off (encodeInt (W64 xs.length) ++ xs)) off = xs := by
  have hi := intAt_updateBytes bs xs off (W64 xs.length) h
  have ht : (bs.take off ++ encodeInt (W64 xs.length)).length = off + 8 := by
    simp [encodeInt_length]; omega
  have hn : uint.nat (W64 (xs.length : Int)) = xs.length := by word
  simp only [bytesAt, hi, hn]
  have := subslice_append_mid (bs.take off ++ encodeInt (W64 xs.length)) xs
    (bs.drop (off + (encodeInt (W64 xs.length) ++ xs).length))
  rw [ht] at this
  simp only [updateBytes, List.append_assoc] at this ⊢
  exact this

/-- Writing `e` at `off`, then `xs` just after it, is writing `e ++ xs` at `off`. -/
theorem updateBytes_updateBytes (bs e xs : List w8) (off : Nat)
    (h : off + e.length + xs.length ≤ bs.length) :
    updateBytes (updateBytes bs off e) (off + e.length) xs = updateBytes bs off (e ++ xs) := by
  have ht : (bs.take off).length = off := by simp; omega
  have hAe : (bs.take off ++ e).length = off + e.length := by simp [ht]
  unfold updateBytes
  rw [List.take_left' hAe, ← List.drop_drop, List.drop_left' hAe, List.drop_drop]
  simp [List.append_assoc, Nat.add_assoc]

/-- Slicing `[lo, lo + l)` within a slice of length `len` (an index into the page that
fits in it): the bounds Go checks, and the indices as natural numbers. -/
theorem slice_bounds (len lo l : w64) (n : Nat)
    (hn : n = sint.nat len) (h0 : 0 ≤ sint.Z len) (h : uint.Z lo + uint.Z l ≤ n) :
    (0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z (lo + l) ∧ sint.Z (lo + l) ≤ sint.Z len) ∧
    sint.nat lo = uint.nat lo ∧ sint.nat (lo + l) = uint.nat lo + uint.nat l := by
  subst hn
  simp only [sint.nat] at h
  refine ⟨⟨by word, by word, by word⟩, by word, by word⟩

/-! ## Blocks as keys of maps -/

instance [GooseExts] : DecidableEq BlockId := fun _ _ => Classical.propDecidable _

theorem blockId_ext [GooseExts] {b b' : BlockId} (h1 : b.Filename' = b'.Filename')
    (h2 : uint.nat b.Number' = uint.nat b'.Number') : b = b' := by
  obtain ⟨f, n⟩ := b; obtain ⟨f', n'⟩ := b'
  obtain rfl : f = f' := h1
  obtain rfl : n = n' := BitVec.eq_of_toNat_eq h2
  rfl

instance [GooseExts] : Pos.Countable BlockId :=
  .ofInjective (fun b => Pos.Countable.encode (b.Filename', b.Number')) fun a b h => by
    have h := Pos.encode_inj h
    simp only [Prod.mk.injEq] at h
    exact blockId_ext h.1 (congrArg uint.nat h.2)

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.file :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.file :=
  build_get_is_pkg_init_wf

include hG in
/-- Different blocks are different Go values. (Not an instance: `go.IntoValInj` does not mention
`GF`.) -/
theorem intoValInj_blockId : go.IntoValInj BlockId where
  intoVal_inj a b heq := by
    -- the fields of equal values are equal
    have hf := (BlockId.TypeAssumptions.get_Filename a).isGoStep_det_internal.isGoStep_pure_det
    have hf' := (BlockId.TypeAssumptions.get_Filename b).isGoStep_det_internal.isGoStep_pure_det
    rw [heq, hf'] at hf
    have hn := (BlockId.TypeAssumptions.get_Number a).isGoStep_det_internal.isGoStep_pure_det
    have hn' := (BlockId.TypeAssumptions.get_Number b).isGoStep_det_internal.isGoStep_pure_det
    rw [heq, hn'] at hn
    have h1 : Val #(a.Filename') = Val #(b.Filename') := (congrFun hf (Val #(b.Filename'))).mp rfl
    have h2 : Val #(a.Number') = Val #(b.Number') := (congrFun hn (Val #(b.Number'))).mp rfl
    exact blockId_ext (go.intoVal_inj (Expr.Val.inj h1))
      (congrArg uint.nat (go.intoVal_inj (Expr.Val.inj h2)))

/-- A block can be the key of a Go map: comparing blocks is equality. -/
instance safeMapKey_blockId (k : BlockId) :
    SafeMapKey (GF := GF) (keys := mapKeys_all BlockId) BlockId.ty k where
  key_ok := trivial
  wp_go_eq_map_key k' _ s E Φ := by
    iintro HΦ
    rcases k with ⟨f1, n1⟩; rcases k' with ⟨f2, n2⟩
    wp_auto
    by_cases hf : f1 = f2
    · subst hf
      wp_auto
      by_cases hn : n1 = n2
      · subst hn; simp only [_root_.decide_true]; iapply HΦ
      · rw [_root_.decide_eq_false hn]
        simp only [BlockId.mk.injEq, _root_.true_and, _root_.decide_eq_false hn]
        iapply HΦ
    · simp only [BlockId.mk.injEq, hf, _root_.false_and, _root_.decide_false]
      wp_auto; iapply HΦ

/-- The page at `p` holds the bytes `bs`: its field `buf` is a slice that owns them. -/
def ownPage (p : Loc) (bs : List w8) : IProp GF :=
  iprop(∃ s : GoSlice,
    "Hbuf" ∷ (p.[Page, go!"buf"] ↦ s : IProp GF) ∗
    "Hs" ∷ s ↦* bs)

/-- Put back the three parts of a slice divided by `ownSlice_slice`, with new contents
`xs` in the middle. -/
theorem ownSlice_update (s : GoSlice) (bs xs : List w8) (lo hi : w64)
    (hb : 0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z s.len)
    (hlen : bs.length = sint.nat s.len) (hx : xs.length = sint.nat hi - sint.nat lo) :
    (slice.slice s w8 (W64 0) lo ↦* bs.take (sint.nat lo) ∗
      slice.slice s w8 lo hi ↦* xs ∗
      slice.slice s w8 hi s.len ↦* bs.drop (sint.nat hi) : IProp GF) ⊢
    s ↦* (bs.take (sint.nat lo) ++ xs ++ bs.drop (sint.nat hi)) := by
  have hb' := hb
  simp only [sint.Z] at hb'
  have hlo : sint.nat lo ≤ bs.length := by rw [hlen]; simp only [sint.nat]; omega
  have hlh : sint.nat lo ≤ sint.nat hi := by simp only [sint.nat]; omega
  have hl := list_slice3 (bs.take (sint.nat lo)) xs (bs.drop (sint.nat hi)) (sint.nat lo)
    (sint.nat hi) (by simp; omega) hx hlh
  iintro ⟨H1, H2, H3⟩
  iapply (ownSlice_slice lo hi s (DFrac.own 1) _ hb).2
  rw [hl.1, hl.2.1, hl.2.2]
  iframe

end wps

end github_com.iasakura.verified_simple_db.simpledb.file

end Perennial
