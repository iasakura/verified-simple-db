/-
Shared definitions of the proofs of
`github.com/iasakura/verified-simple-db/simpledb/tx/concurrency`: the package's `isPkgInit`, the
kinds of locks, and the locks on a block.
-/
module

public import Perennial.Proof.time.Base
public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

/-! ## Fractions -/

/-- The fraction that goes with one slock. -/
def slockFrac : Qp := ⟨1 / 2 ^ 64, by decide +kernel⟩

/-- The fraction that is left when there are `n` slocks. -/
def restFrac (n : Nat) : Qp :=
  if h : n < 2 ^ 64 then ⟨(2 ^ 64 - n) / 2 ^ 64, by
    have : (n : Rat) < 2 ^ 64 := by exact_mod_cast h
    grind⟩ else 1

theorem restFrac_zero : restFrac 0 = 1 := by
  apply Subtype.ext; simp [restFrac]; decide +kernel

theorem restFrac_succ {n : Nat} (h : n + 1 < 2 ^ 64) :
    restFrac n = restFrac (n + 1) + slockFrac := by
  apply Subtype.ext
  have h' : n < 2 ^ 64 := by omega
  simp only [restFrac, dite_eq_left h, dite_eq_left h', slockFrac]
  show _ = _ + _
  push_cast
  grind

/-- An slock and the rest are everything, if there is no other slock. -/
theorem restFrac_one : restFrac 1 + slockFrac = 1 := by
  rw [← restFrac_succ (n := 0) (by decide), restFrac_zero]

/-! ## Locks -/

/-- The kinds of locks that a transaction can have on a block. -/
inductive LockKind where
  /-- A shared lock. -/
  | slock
  /-- An exclusive lock. -/
  | xlock
  deriving DecidableEq

/-- The value that stands for the lock in the field `locks` of a `ConcurrencyMgr`. -/
def LockKind.isXLock : LockKind → Bool
  | .slock => false
  | .xlock => true

/-- The fraction that goes with the lock. -/
def LockKind.frac : LockKind → Qp
  | .slock => slockFrac
  | .xlock => 1

instance : Pos.Countable LockKind :=
  .ofInjective (fun k => Pos.Countable.encode (A := Option Unit)
    (match k with | .slock => none | .xlock => some ())) fun a b h => by
    have h := Pos.encode_inj h
    cases a <;> cases b <;> simp_all

/-- The locks that all transactions together have on one block, if there are any. -/
inductive BlockLocks where
  /-- `n` transactions have an slock. -/
  | shared (n : Nat)
  /-- One transaction has the xlock. -/
  | exclusive

/-- The value that stands for the locks in the field `locks` of a `LockTable`. -/
def BlockLocks.val : BlockLocks → w64
  | .shared n => W64 n
  | .exclusive => W64 (-1)

/-- The kind of the locks. -/
def BlockLocks.kind : BlockLocks → LockKind
  | .shared _ => .slock
  | .exclusive => .xlock

/-- There is at least one slock, and not more than `maxSLocks`. -/
def BlockLocks.Wf : BlockLocks → Prop
  | .shared n => 1 ≤ n ∧ n < 2 ^ 63
  | .exclusive => True

/-! ## Initialization of the package -/

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency :=
  build_get_is_pkg_init_wf

end init

end github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

end Perennial
