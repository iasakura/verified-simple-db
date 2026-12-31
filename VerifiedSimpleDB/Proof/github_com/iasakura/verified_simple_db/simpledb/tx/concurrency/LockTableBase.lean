/-
The ghost state and the invariants of a `LockTable`.

The client of a lock table chooses what the locks protect: a proposition `R blk q` for each block
`blk` and each fraction `q` (`LockResource`). For the blocks of a buffer manager, this is the
ownership of the versions of the block. A transaction with an slock on `blk` has
`R blk slockFrac`, and a transaction with the xlock has `R blk 1`.

What the clients see (`γ : LockTableNames` names the ghost state of one lock table):

* `isLockTable lt γ R` (persistent): `lt` is a lock table, whose locks protect `R`;
* `isBlockLock γ R blk` (persistent): the locks on `blk` protect `R blk`. A client gets it for
  `R blk 1`, at any time (`isBlockLock_alloc`);
* `ownLock γ blk k`: the transaction has a lock of the kind `k` on `blk`. An xlock excludes all
  other locks on the block (`ownLock_xlock`).

Who owns `R blk 1`:

* the invariant of `isBlockLock γ R blk`, while no transaction has a lock on `blk`;
* the mutex of the lock table and the `n` transactions that have an slock on `blk`: each of the
  transactions has `R blk slockFrac`, and the mutex has `R blk (restFrac n)`;
* the transaction that has the xlock on `blk`.
-/
module

public import Perennial.Proof.sync.Results
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

namespace github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

open github_com.iasakura.verified_simple_db.simpledb.file

/-- The ghost names of a lock table. -/
structure LockTableNames where
  /-- The kind of the locks on each block that is locked (`GMap BlockId LockKind`). The
  transactions that have the locks divide the ownership of an entry. -/
  locks : GName
  /-- The blocks that are locked (`GMap BlockId Unit`). While a block is locked, the invariant
  of `isBlockLock` has its entry in place of `R blk 1`. -/
  taken : GName

def lockN : Namespace := nroot .@ "simpledb.lock"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

/-- What the locks on blocks can protect: `R blk q` is the part `q` of the ownership of
something that belongs to the block `blk`. -/
class LockResource (R : BlockId → Qp → IProp GF) : Prop where
  timeless (blk : BlockId) (q : Qp) : Timeless (R blk q)
  /-- The ownership can be divided, and put together again. -/
  divide (blk : BlockId) (q1 q2 : Qp) : R blk (q1 + q2) ⊣⊢ R blk q1 ∗ R blk q2
  /-- With `R blk 1`, nobody else has a part. -/
  exclusive (blk : BlockId) (q : Qp) : R blk 1 ∗ R blk q ⊢ False

/-- The transaction has a lock of the kind `k` on the block `blk`. -/
def ownLock (γ : LockTableNames) (blk : BlockId) (k : LockKind) : IProp GF :=
  ghostMapElem γ.locks blk (.own k.frac) k

/-- What holds at every step of the program for a block that can be locked: `R blk 1` is here, or
the block is locked. -/
def blockLockInv (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) : IProp GF :=
  iprop(R blk 1 ∨ ghostMapElem γ.taken blk (.own 1) ())

/-- The locks on the block `blk` protect `R blk`. -/
def isBlockLock (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) : IProp GF :=
  inv lockN (blockLockInv γ R blk)

instance (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) :
    Persistent (isBlockLock (GF := GF) γ R blk) := by unfold isBlockLock; infer_instance

/-- What the mutex keeps for the block `blk` with the locks `b`: what is left of `R blk 1` and of
the entry of `γ.locks`. -/
def ownRest (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) :
    BlockLocks → IProp GF
  | .shared n => iprop(ghostMapElem γ.locks blk (.own (restFrac n)) LockKind.slock ∗
      R blk (restFrac n))
  | .exclusive => iprop(True)

/-- The ghost state of the locks `locks`. A block that is not in `locks` is not locked. -/
def ownLocks (γ : LockTableNames) (R : BlockId → Qp → IProp GF)
    (locks : GMap BlockId BlockLocks) : IProp GF :=
  iprop("Hkinds" ∷ ghostMapAuth γ.locks 1 (GMap.fmap BlockLocks.kind locks) ∗
    "Htaken" ∷ ghostMapAuth γ.taken 1 (GMap.domSet locks) ∗
    "Hrest" ∷ ([∗map] blk ↦ b ∈ locks, isBlockLock γ R blk ∗ ownRest γ R blk b) ∗
    "%Hwf" ∷ ⌜∀ (blk : BlockId) (b : BlockLocks), locks !! blk = some b → b.Wf⌝)

/-- What the mutex protects. `m` is the Go map of the lock table. -/
def ownLockTable (m : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF)
    (locks : GMap BlockId BlockLocks) : IProp GF :=
  iprop("Hm" ∷ m ↦$ GMap.fmap BlockLocks.val locks ∗ "Hlocks" ∷ ownLocks γ R locks)

/-- The mutex `mu` as a `sync.Locker`. -/
abbrev mutexLocker (mu : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType sync.Mutex.ty) #mu

/-- `lt` is a lock table, whose locks protect `R`. -/
def isLockTable (lt : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) : IProp GF :=
  iprop(∃ (mu cond m : Loc) (maxWait : w64) (γm : internal.sync.LockNames),
    "#mu" ∷ lt.[LockTable, go!"mu"] ↦□ mu ∗
    "#unlocked" ∷ lt.[LockTable, go!"unlocked"] ↦□ cond ∗
    "#locks" ∷ lt.[LockTable, go!"locks"] ↦□ m ∗
    "#maxWait" ∷ lt.[LockTable, go!"maxWait"] ↦□ maxWait ∗
    "#Hcond" ∷ sync.isCond cond (mutexLocker mu) ∗
    "#Hlock" ∷ sync.isMutex γm mu iprop(∃ locks : GMap BlockId BlockLocks, ownLockTable m γ R locks))

instance (lt : Loc) (γ : LockTableNames) (R : BlockId → Qp → IProp GF) :
    Persistent (isLockTable (GF := GF) lt γ R) := by unfold isLockTable; infer_instance

/-- What a transaction needs to ask the lock table for a lock of the kind `k` on `blk`. -/
def beforeLock (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) :
    LockKind → IProp GF
  | .slock => isBlockLock γ R blk
  | .xlock => ownLock γ blk .slock

/-- What the transaction has when it got the lock. It keeps the `R blk slockFrac` that it got with
its slock, so it has `R blk 1` when it got the xlock. -/
def afterLock (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) :
    LockKind → IProp GF
  | .slock => iprop(ownLock γ blk .slock ∗ R blk slockFrac)
  | .xlock => iprop(ownLock γ blk .xlock ∗ R blk (restFrac 1))

/-! ## What the clients use -/

/-- From `R blk 1` on, the locks on `blk` protect `R blk`. -/
theorem isBlockLock_alloc (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId)
    (E : CoPset) : R blk 1 ⊢ |={E}=> isBlockLock γ R blk := by
  iintro H
  unfold isBlockLock
  iapply inv_alloc
  inext
  unfold blockLockInv
  ileft
  iexact H

/-- If a transaction has the xlock on a block, then no other lock on the block exists. -/
theorem ownLock_xlock (γ : LockTableNames) (blk : BlockId) (k : LockKind) :
    ⊢ ownLock (GF := GF) γ blk .xlock -∗ ownLock γ blk k -∗ False := by
  unfold ownLock
  iintro H1 H2
  ihave %H := ghostMapElem_valid_2 _ _ _ _ _ _ $$ H1 H2
  exact absurd (DFrac.valid_own_op H.1)
    (by have : (1 : Qp).val = 1 := rfl; simp only [LockKind.frac]; grind)

/-! ## Getting and releasing locks -/

instance (R : BlockId → Qp → IProp GF) [H : LockResource R] (blk : BlockId) (q : Qp) :
    Timeless (R blk q) := H.timeless blk q

instance (γ : LockTableNames) (R : BlockId → Qp → IProp GF) [LockResource R] (blk : BlockId) :
    Timeless (blockLockInv (GF := GF) γ R blk) := by unfold blockLockInv; infer_instance

theorem ownRest_shared (γ : LockTableNames) (R : BlockId → Qp → IProp GF) (blk : BlockId) (n : Nat) :
    ownRest γ R blk (.shared n) =
      iprop(ghostMapElem γ.locks blk (.own (restFrac n)) LockKind.slock ∗ R blk (restFrac n)) := rfl

/-- What goes with an slock, taken from the rest. -/
theorem ownRest_slock {γ : LockTableNames} {R : BlockId → Qp → IProp GF} [H : LockResource R]
    {blk : BlockId} {n : Nat} (hn : n + 1 < 2 ^ 64) :
    ownRest γ R blk (.shared n) ⊣⊢
      ownRest γ R blk (.shared (n + 1)) ∗ ownLock γ blk .slock ∗ R blk slockFrac := by
  have hdiv := (ghostMapElem_fractional (GF := GF) blk γ.locks LockKind.slock).fractional
    (restFrac (n + 1)) slockFrac
  unfold ownRest ownLock
  simp only [LockKind.frac]
  rw [restFrac_succ hn]
  constructor
  · iintro ⟨H1, H2⟩
    icases hdiv.1 $$ H1 with ⟨H1, H1'⟩
    icases (H.divide _ _ _).1 $$ H2 with ⟨H2, H2'⟩
    iframe
  · iintro ⟨⟨H1, H2⟩, H1', H2'⟩
    isplitl [H1 H1']
    · iapply hdiv.2
      iframe
    · iapply (H.divide _ _ _).2
      iframe

/-- A block that is not locked gets the locks `b`: the invariant gives `R blk 1`. -/
theorem ownLocks_insert {γ : LockTableNames} {R : BlockId → Qp → IProp GF} [H : LockResource R]
    {locks : GMap BlockId BlockLocks} {blk : BlockId} {b : BlockLocks}
    (h : locks !! blk = none) (hb : b.Wf) :
    ⊢ ownLocks γ R locks -∗ isBlockLock γ R blk ={⊤}=∗
      (ghostMapElem γ.locks blk (.own 1) b.kind ∗ R blk 1) ∗
      (ownRest γ R blk b -∗ ownLocks γ R (<[blk := b]> locks)) := by
  unfold ownLocks
  iintro H #Hblk
  iNamed H
  ihave #Hinv : inv lockN (blockLockInv γ R blk) $$ []
  · unfold isBlockLock; iexact Hblk
  imod inv_acc_timeless (E := ⊤) (N := lockN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold blockLockInv
  icases HI with (HR | Hdep)
  rotate_left
  · ihave %h' := ghost_map_lookup $$ Htaken Hdep
    exact absurd h' (by simp [GMap.domSet, h])
  imod ghost_map_insert blk () (by simp [GMap.domSet, h]) $$ Htaken with ⟨Htaken, Hdep⟩
  imod HcloseI $$ [Hdep] with -
  · iright; iexact Hdep
  imod ghost_map_insert blk b.kind (by simp [h]) $$ Hkinds with ⟨Hkinds, Hkind⟩
  imodintro
  iframe Hkind HR
  iintro Hb
  rw [GMap.fmap_insert, show GMap.domSet (<[blk := b]> locks) = <[blk := ()]> (GMap.domSet locks)
    from GMap.fmap_insert _ _ _ _]
  iframe Hkinds Htaken
  isplitl
  · iapply (BigSepM.bigSepM_insert h).2
    iframe Hrest Hb Hblk
  · ipureintro
    intro blk' b' h'
    rcases (GMap.lookup_insert_Some _ _ _ _ _).1 h' with ⟨rfl, rfl⟩ | ⟨-, h'⟩
    · exact hb
    · exact Hwf _ _ h'

/-- What the mutex keeps for a block that is locked, and what gives `ownLocks` back after a change
that keeps the kind of the locks. -/
theorem ownLocks_open {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    {locks : GMap BlockId BlockLocks} {blk : BlockId} {b : BlockLocks}
    (h : locks !! blk = some b) :
    ownLocks γ R locks ⊢ ownRest γ R blk b ∗
      ∀ b' : BlockLocks, ⌜b'.kind = b.kind ∧ b'.Wf⌝ -∗ ownRest γ R blk b' -∗
        ownLocks γ R (<[blk := b']> locks) := by
  unfold ownLocks
  iintro H
  iNamed H
  icases BigSepM.bigSepM_insert_acc h $$ Hrest with ⟨⟨#Hblk, Hb⟩, Hrest⟩
  iframe Hb
  iintro %b' %hb' Hb
  rw [GMap.fmap_insert, hb'.1, GMap.insert_id (GMap.fmap BlockLocks.kind locks) blk b.kind
      (by simp [h]),
    show GMap.domSet (<[blk := b']> locks) = <[blk := ()]> (GMap.domSet locks)
      from GMap.fmap_insert _ _ _ _,
    GMap.insert_id (GMap.domSet locks) blk () (by simp [GMap.domSet, h])]
  iframe Hkinds Htaken
  isplitl
  · iapply Hrest
    iframe Hb Hblk
  · ipureintro
    intro blk' b'' h'
    rcases (GMap.lookup_insert_Some _ _ _ _ _).1 h' with ⟨rfl, rfl⟩ | ⟨-, h'⟩
    · exact hb'.2
    · exact Hwf _ _ h'

theorem ownLocks_wf {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    {locks : GMap BlockId BlockLocks} :
    ownLocks γ R locks ⊢ ⌜∀ (blk : BlockId) (b : BlockLocks), locks !! blk = some b → b.Wf⌝ := by
  unfold ownLocks
  iintro H
  iNamed H
  ipureintro; exact Hwf

/-- The locks on a block that a transaction has a lock on. -/
theorem ownLocks_lookup {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    {locks : GMap BlockId BlockLocks} {blk : BlockId} {k : LockKind} :
    ⊢ ownLocks γ R locks -∗ ownLock γ blk k -∗
      ⌜∃ b : BlockLocks, locks !! blk = some b ∧ b.kind = k ∧ b.Wf⌝ := by
  unfold ownLocks ownLock
  iintro H Hlock
  iNamed H
  ihave %h := ghost_map_lookup $$ Hkinds Hlock
  ipureintro
  obtain ⟨b, hk, hb⟩ := (GMap.lookup_fmap_Some _ _ _ _).1 h
  exact ⟨b, hb, hk, Hwf _ _ hb⟩

/-- The first slock on a block. -/
theorem ownLocks_slock_first {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    [H : LockResource R] {locks : GMap BlockId BlockLocks} {blk : BlockId}
    (h : locks !! blk = none) :
    ⊢ ownLocks γ R locks -∗ isBlockLock γ R blk ={⊤}=∗
      ownLocks γ R (<[blk := .shared 1]> locks) ∗ ownLock γ blk .slock ∗ R blk slockFrac := by
  iintro H #Hblk
  imod ownLocks_insert (b := .shared 1) h ⟨by decide, by decide⟩ $$ H Hblk with ⟨⟨Hk, HR⟩, H⟩
  icases (ownRest_slock (n := 0) (by decide)).1 $$ [Hk HR] with ⟨Hb, $, $⟩
  · rw [ownRest_shared, restFrac_zero]
    simp only [BlockLocks.kind]
    iframe Hk HR
  imodintro
  iapply H $$ Hb

/-- One more slock on a block. -/
theorem ownLocks_slock_next {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    [H : LockResource R] {locks : GMap BlockId BlockLocks} {blk : BlockId} {n : Nat}
    (h : locks !! blk = some (.shared n)) (hn : n + 1 < 2 ^ 63) :
    ownLocks γ R locks ⊢
      ownLocks γ R (<[blk := .shared (n + 1)]> locks) ∗ ownLock γ blk .slock ∗ R blk slockFrac := by
  iintro H
  icases ownLocks_open h $$ H with ⟨Hb, H⟩
  icases (ownRest_slock (by omega)).1 $$ Hb with ⟨Hb, $, $⟩
  iapply H $$ [] Hb
  ipureintro; exact ⟨rfl, by simp only [BlockLocks.Wf]; omega⟩

/-- The only slock on a block becomes the xlock. -/
theorem ownLocks_xlock {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    {locks : GMap BlockId BlockLocks} {blk : BlockId}
    (h : locks !! blk = some (.shared 1)) :
    ⊢ ownLocks γ R locks -∗ ownLock γ blk .slock ==∗
      ownLocks γ R (<[blk := .exclusive]> locks) ∗ ownLock γ blk .xlock ∗ R blk (restFrac 1) := by
  unfold ownLocks ownLock
  iintro H Hlock
  iNamed H
  icases BigSepM.bigSepM_insert_acc h $$ Hrest with ⟨⟨#Hblk, Hb⟩, Hrest⟩
  unfold ownRest
  icases Hb with ⟨Hk, $⟩
  ihave Hk : ghostMapElem γ.locks blk (.own 1) LockKind.slock $$ [Hk Hlock]
  · rw [← restFrac_one]
    iapply (ghostMapElem_fractional blk γ.locks LockKind.slock).fractional _ _ |>.2
    simp only [LockKind.frac]
    iframe Hk Hlock
  imod ghost_map_update LockKind.xlock $$ Hkinds Hk with ⟨Hkinds, Hk⟩
  imodintro
  simp only [LockKind.frac]
  iframe Hk
  rw [GMap.fmap_insert, show BlockLocks.exclusive.kind = LockKind.xlock from rfl,
    show GMap.domSet (<[blk := BlockLocks.exclusive]> locks) = <[blk := ()]> (GMap.domSet locks)
      from GMap.fmap_insert _ _ _ _,
    GMap.insert_id (GMap.domSet locks) blk () (by simp [GMap.domSet, h])]
  iframe Hkinds Htaken
  isplitl
  · iapply Hrest
    iframe Hblk
  · ipureintro
    intro blk' b' h'
    rcases (GMap.lookup_insert_Some _ _ _ _ _).1 h' with ⟨rfl, rfl⟩ | ⟨-, h'⟩
    · trivial
    · exact Hwf _ _ h'

/-- The release of an slock on a block that has more slocks. -/
theorem ownLocks_unlock_next {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    [H : LockResource R] {locks : GMap BlockId BlockLocks} {blk : BlockId} {n : Nat}
    (h : locks !! blk = some (.shared (n + 1))) (hn : 1 ≤ n ∧ n + 1 < 2 ^ 63) :
    ⊢ ownLocks γ R locks -∗ ownLock γ blk .slock -∗ R blk slockFrac -∗
      ownLocks γ R (<[blk := .shared n]> locks) := by
  iintro H Hlock HR
  icases ownLocks_open h $$ H with ⟨Hb, H⟩
  iapply H $$ [] [Hb Hlock HR]
  · ipureintro; exact ⟨rfl, by simp only [BlockLocks.Wf]; omega⟩
  · iapply (ownRest_slock (by omega)).2
    iframe

/-- The release of the last lock on a block: `R blk 1` goes back to the invariant. -/
theorem ownLocks_unlock_last {γ : LockTableNames} {R : BlockId → Qp → IProp GF}
    [H : LockResource R] {locks : GMap BlockId BlockLocks} {blk : BlockId} {k : LockKind}
    (h : locks !! blk = some (match k with | .slock => .shared 1 | .xlock => .exclusive)) :
    ⊢ ownLocks γ R locks -∗ ownLock γ blk k -∗ R blk k.frac ={⊤}=∗
      ownLocks γ R (GMap.delete blk locks) := by
  unfold ownLocks
  iintro H Hlock HR
  iNamed H
  icases (BigSepM.bigSepM_delete h).1 $$ Hrest with ⟨⟨#Hblk, Hb⟩, Hrest⟩
  ihave ⟨Hk, HR⟩ : ghostMapElem γ.locks blk (.own 1) k ∗ R blk 1 $$ [Hb Hlock HR]
  · cases k with
    | slock =>
      ihave H := (ownRest_slock (γ := γ) (R := R) (blk := blk) (n := 0) (by decide)).2 $$ [Hb Hlock HR]
      · simp only [LockKind.frac]
        iframe
      rw [ownRest_shared, restFrac_zero]
      iexact H
    | xlock =>
      unfold ownLock
      simp only [LockKind.frac]
      iframe
  ihave #Hinv : inv lockN (blockLockInv γ R blk) $$ []
  · unfold isBlockLock; iexact Hblk
  imod inv_acc_timeless (E := ⊤) (N := lockN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold blockLockInv
  icases HI with (HR' | Hdep)
  · iexfalso
    iapply H.exclusive blk 1
    iframe
  imod HcloseI $$ [HR] with -
  · ileft; iexact HR
  imod ghost_map_delete $$ Htaken Hdep with Htaken
  imod ghost_map_delete $$ Hkinds Hk with Hkinds
  imodintro
  rw [GMap.fmap_delete, show GMap.domSet (GMap.delete blk locks) = GMap.delete blk (GMap.domSet locks)
    from GMap.fmap_delete _ _ _]
  iframe Hkinds Htaken Hrest
  ipureintro
  intro blk' b' h'
  exact Hwf _ _ ((GMap.lookup_delete_Some _ _ _ _).1 h').2

end defs

end github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

end Perennial
