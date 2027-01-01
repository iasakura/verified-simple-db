/-
The ghost state and the invariants of the transactions.

What the clients see (`γ : TxNames` names the ghost state of one `TransactionMgr`):

* `isTransactionMgr tm γ` (persistent): `tm` is a transaction manager;
* `ownDatabase γ db`: what the committed transactions have left in the blocks (`db.blocks`), and the
  number of blocks of each file (`db.sizes`). There is one. `Commit` and `Append` change it in one
  step. So the clients can share it in an invariant of their own, which says what is true of the
  database whenever no transaction is in progress;
* `isDatabaseBlock γ blk` and `isDatabaseFile γ f` (persistent): transactions can use the block `blk`,
  the file `f`;
* `ownTransaction tx γ t view`: the transaction `tx`, with the number `t`, has not ended. `view : TxView`
  is what it has read, changed and pinned. What it has read does not change until its end
  (`ownTransaction_agrees`).

Who owns what.

* The locks on a block protect `ownBlockPart γ blk 1 c`: the block holds `c` (`ownContents`, from the
  recovery manager), and `c` is what the committed transactions have left in it. So both are the same
  while no transaction has the xlock.
* The locks on the block identifier `endBlock f`, which stands for the end of the file `f`, protect
  `ownSizePart γ f 1 n`: the file has `n` blocks.
* A transaction that has changed the block `blk` has the two parts of `ownBlockPart` with different
  contents.
-/
module

public import Perennial.Proof.github_com.goose_lang.std.std_core.Base
public import Perennial.Proof.sync.Results
public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.tx
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.tx

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery

/-! ## The state of the database, and of a transaction -/

section pure
variable [GooseExts]

/-- The number in the block identifier that stands for the end of a file. No block has it. -/
def endNumber : w64 := W64 18446744073709551615

/-- The block identifier that stands for the end of the file `f` (`endOfFile` in Go). -/
def endBlock (f : GoString) : BlockId := { Filename' := f, Number' := endNumber }

/-- The block `k` of the file `f`. -/
def fileBlock (f : GoString) (k : Nat) : BlockId := { Filename' := f, Number' := W64 k }

/-- What the committed transactions have left. -/
structure Database where
  /-- The contents of each block. -/
  blocks : GMap BlockId DiskBlock
  /-- The number of blocks of each file. -/
  sizes : GMap GoString Nat

/-- The blocks of the database are the blocks of its files, and have the length of a block. -/
structure Database.Wf (db : Database) : Prop where
  blocks : ∀ blk, (db.blocks !! blk).isSome ↔
    ∃ n, db.sizes !! blk.Filename' = some n ∧ uint.nat blk.Number' < n
  length : ∀ blk c, db.blocks !! blk = some c → c.length = diskBlockSize

/-- The database after the commit of a transaction that has changed the blocks `writes`. -/
def Database.commit (db : Database) (writes : GMap BlockId DiskBlock) : Database :=
  { db with blocks := writes ∪ db.blocks }

/-- The database after a block of zeros, `blk`, was added to its file. -/
def Database.append (db : Database) (blk : BlockId) : Database where
  blocks := db.blocks.insert blk zeroBlock
  sizes := db.sizes.insert blk.Filename' (uint.nat blk.Number' + 1)

/-- What a transaction that has not ended knows. -/
structure TxView where
  /-- The blocks that it has read or changed, with what the committed transactions have left in
  them. -/
  reads : GMap BlockId DiskBlock
  /-- The blocks that it has changed, with what they hold. -/
  writes : GMap BlockId DiskBlock
  /-- The files whose size it has read or changed, with their number of blocks. -/
  sizes : GMap GoString Nat
  /-- How many times it has pinned each block. -/
  pins : GMap BlockId Nat

/-- A transaction that has done nothing. -/
def TxView.empty : TxView := ⟨∅, ∅, ∅, ∅⟩

/-- What the transaction knows of the contents of the block `blk`: its own last write, or else what it
has read. -/
def TxView.block (v : TxView) (blk : BlockId) : Option DiskBlock :=
  (v.writes !! blk).or (v.reads !! blk)

/-- What the transaction can find in the block `blk`: `c` has the length of a block, and if the
transaction knows the contents of `blk`, they are `c`. -/
structure TxView.Finds (v : TxView) (blk : BlockId) (c : DiskBlock) : Prop where
  length : c.length = diskBlockSize
  known : ∀ c', v.block blk = some c' → c' = c

/-- The transaction finds `c` in the block `blk`. -/
def TxView.read (v : TxView) (blk : BlockId) (c : DiskBlock) : TxView :=
  { v with reads := v.reads ∪ {[blk := c]} }

/-- The transaction finds `c` in the block `blk`, and changes it to `c'`. -/
def TxView.write (v : TxView) (blk : BlockId) (c c' : DiskBlock) : TxView :=
  { v.read blk c with writes := v.writes.insert blk c' }

/-- The file `f` has `n` blocks. -/
def TxView.size (v : TxView) (f : GoString) (n : Nat) : TxView :=
  { v with sizes := v.sizes.insert f n }

/-- `pins` with one more pin of the block `blk`. -/
def addPin (pins : GMap BlockId Nat) (blk : BlockId) : GMap BlockId Nat :=
  pins.insert blk ((pins !! blk).getD 0 + 1)

/-- `pins` with one pin of the block `blk` less. -/
def removePin (pins : GMap BlockId Nat) (blk : BlockId) : GMap BlockId Nat :=
  if (pins !! blk).getD 0 ≤ 1 then GMap.delete blk pins
  else pins.insert blk ((pins !! blk).getD 0 - 1)

/-- The transaction gets a pin of the block `blk`. -/
def TxView.pin (v : TxView) (blk : BlockId) : TxView := { v with pins := addPin v.pins blk }

/-- The transaction gives back a pin of the block `blk`. -/
def TxView.unpin (v : TxView) (blk : BlockId) : TxView := { v with pins := removePin v.pins blk }

/-- What the transaction has read is what the committed transactions have left in the database `db`. -/
structure TxView.Agrees (v : TxView) (db : Database) : Prop where
  reads : ∀ blk c, v.reads !! blk = some c → db.blocks !! blk = some c
  sizes : ∀ f n, v.sizes !! f = some n → db.sizes !! f = some n

/-- The transaction has the locks `locks`: an xlock on each block that it has changed, and a lock on
each block and each file that it has read. `old` are the blocks that it has changed, with what they
held before. -/
structure TxView.Locked (v : TxView) (locks : GMap BlockId LockKind)
    (old : GMap BlockId DiskBlock) : Prop where
  reads : ∀ blk, (v.reads !! blk).isSome → (locks !! blk).isSome ∧ blk.Number' ≠ endNumber
  writes : ∀ blk, (v.writes !! blk).isSome → locks !! blk = some .xlock ∧ (v.reads !! blk).isSome
  sizes : ∀ f, (v.sizes !! f).isSome → (locks !! endBlock f).isSome
  old : ∀ blk, old !! blk = if (v.writes !! blk).isSome then v.reads !! blk else none
  length : ∀ blk c, v.reads !! blk = some c ∨ v.writes !! blk = some c → c.length = diskBlockSize

end pure

/-- The ghost names of the transactions of one `TransactionMgr`. -/
structure TxNames where
  /-- The names of the recovery manager, with those of the buffer manager and the log manager. -/
  recovery : RecoveryNames
  /-- The names of the lock table. -/
  locks : LockTableNames
  /-- What the committed transactions have left in each block (`GMap BlockId DiskBlock`). -/
  blocks : GName
  /-- The number of blocks of each file (`GMap GoString Nat`). -/
  sizes : GName
  /-- The block identifiers that transactions can lock (`GMap BlockId Unit`). -/
  lockable : GName

def txN : Namespace := nroot .@ "simpledb.tx"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.tx :=
  build_get_is_pkg_init_wf

/-- Transactions can lock the block identifier `blk`. -/
def isLockable (γ : TxNames) (blk : BlockId) : IProp GF := ghostMapElem γ.lockable blk .discard ()

/-- Transactions can use the block `blk`. -/
def isDatabaseBlock (γ : TxNames) (blk : BlockId) : IProp GF :=
  iprop(isLockable γ blk ∗ isBlock γ.recovery.buffer blk ∗ ⌜blk.Number' ≠ endNumber⌝)

/-- Transactions can use the file `f`. -/
def isDatabaseFile (γ : TxNames) (f : GoString) : IProp GF := isLockable γ (endBlock f)

/-- The part `q` of the ownership of the block `blk`, if no transaction that has not ended has changed
it: it holds `c`, and `c` is what the committed transactions have left in it. -/
def ownBlockPart (γ : TxNames) (blk : BlockId) (q : Qp) (c : DiskBlock) : IProp GF :=
  iprop(ownContents γ.recovery blk q none c ∗ ghostMapElem γ.blocks blk (.own q) c ∗
    ⌜c.length = diskBlockSize⌝)

/-- The part `q` of the ownership of the end of the file `f`: the file has `n` blocks, and transactions
can use them. -/
def ownSizePart (γ : TxNames) (f : GoString) (q : Qp) (n : Nat) : IProp GF :=
  iprop(ownSize γ.recovery.buffer f q n ∗ ghostMapElem γ.sizes f (.own q) n ∗
    [∗list] k ∈ List.range n, isDatabaseBlock γ (fileBlock f k))

/-- What the locks on the block identifier `blk` protect. -/
def lockResource (γ : TxNames) (blk : BlockId) (q : Qp) : IProp GF :=
  if blk.Number' = endNumber then iprop(∃ n : Nat, ownSizePart γ blk.Filename' q n)
  else iprop(∃ c : DiskBlock, ownBlockPart γ blk q c)

/-- What holds at every step of the program: the locks on each block identifier that transactions can
lock protect `lockResource`. -/
def lockableInv (γ : TxNames) : IProp GF :=
  iprop(∃ blks : GMap BlockId Unit, ghostMapAuth γ.lockable 1 blks ∗
    [∗map] blk ↦ _u ∈ blks, isLockable γ blk ∗ isBlockLock γ.locks (lockResource γ) blk)

/-- What the committed transactions have left. -/
def ownDatabase (γ : TxNames) (db : Database) : IProp GF :=
  iprop("Hdb" ∷ ghostMapAuth γ.blocks 1 db.blocks ∗ "Hsizes" ∷ ghostMapAuth γ.sizes 1 db.sizes ∗
    "%Hdb" ∷ ⌜db.Wf⌝)

theorem ownDatabase_wf {γ : TxNames} {db : Database} : ownDatabase (GF := GF) γ db ⊢ ⌜db.Wf⌝ := by
  unfold ownDatabase
  iintro ⟨-, -, H⟩
  iexact H

/-- What a transaction has with its lock of the kind `k` on the block identifier `blk`. What it has of
a block that it has changed is not here. -/
def ownPart (γ : TxNames) (v : TxView) (blk : BlockId) (k : LockKind) : IProp GF :=
  if blk.Number' = endNumber then
    iprop(∃ n : Nat, ownSizePart γ blk.Filename' k.frac n ∗
      ⌜∀ n', v.sizes !! blk.Filename' = some n' → n' = n⌝)
  else if (v.writes !! blk).isSome then iprop(True)
  else iprop(∃ c : DiskBlock, ownBlockPart γ blk k.frac c ∗ ⌜∀ c', v.reads !! blk = some c' → c' = c⌝)

/-- What the transaction `t` has with all its locks. -/
def ownLocked (γ : TxNames) (v : TxView) (t : w64) (locks : GMap BlockId LockKind)
    (old : GMap BlockId DiskBlock) : IProp GF :=
  iprop("Hparts" ∷ ([∗map] blk ↦ k ∈ locks, ownPart γ v blk k) ∗
    "Hwrites" ∷ ([∗map] blk ↦ c ∈ v.writes, ownContents γ.recovery blk 1 (some t) c) ∗
    "Hold" ∷ ([∗map] blk ↦ c ∈ old, ghostMapElem γ.blocks blk (.own 1) c) ∗
    "%Hlocked" ∷ ⌜v.Locked locks old⌝)

/-- `bl` is the list of the buffers that a transaction has pinned. It has `n` pins for each entry `n` of
`pins`. -/
def ownBufferList (bl : Loc) (γ : BufferNames) (pins : GMap BlockId Nat) : IProp GF :=
  iprop(∃ (bm mb mp : Loc) (buffers : GMap BlockId Loc) (dir logfile : GoString),
    "bm" ∷ bl.[bufferList, go!"bm"] ↦ bm ∗
    "buffers" ∷ bl.[bufferList, go!"buffers"] ↦ mb ∗
    "pins" ∷ bl.[bufferList, go!"pins"] ↦ mp ∗
    "Hbuffers" ∷ mb ↦$ buffers ∗
    "Hpins" ∷ mp ↦$ GMap.fmap (fun n : Nat => W64 n) pins ∗
    "#HisBm" ∷ isBufferMgr bm γ dir logfile ∗
    "Hown" ∷ ([∗map] blk ↦ b ∈ buffers, ownPin γ b blk) ∗
    "%Hdom" ∷ ⌜∀ blk, (buffers !! blk).isSome = (pins !! blk).isSome⌝ ∗
    "%Hcount" ∷ ⌜∀ blk n, pins !! blk = some n → 1 ≤ n ∧ n < 2 ^ 64⌝)

/-- The transaction `tx`, with the number `t`, has not ended. -/
def ownTransaction (tx : Loc) (γ : TxNames) (t : w64) (v : TxView) : IProp GF :=
  iprop(∃ (fm bm rm cm bl : Loc) (dir logfile : GoString) (lm : Loc)
      (locks : GMap BlockId LockKind) (old : GMap BlockId DiskBlock),
    "#fm" ∷ tx.[Transaction, go!"fm"] ↦□ fm ∗
    "#bm" ∷ tx.[Transaction, go!"bm"] ↦□ bm ∗
    "#recoveryMgr" ∷ tx.[Transaction, go!"recoveryMgr"] ↦□ rm ∗
    "#concurMgr" ∷ tx.[Transaction, go!"concurMgr"] ↦□ cm ∗
    "#bufs" ∷ tx.[Transaction, go!"buffers"] ↦□ bl ∗
    "#HisFm" ∷ isFileMgr fm dir ∗
    "#Hrec" ∷ isRecovery lm bm γ.recovery dir logfile ∗
    "#Hrm" ∷ isRecoveryMgr rm γ.recovery t ∗
    "#Hlockable" ∷ inv txN (lockableInv γ) ∗
    "Htx" ∷ ownTx γ.recovery t old ∗
    "Hcm" ∷ ownConcurrencyMgr cm γ.locks (lockResource γ) locks ∗
    "Hlocked" ∷ ownLocked γ v t locks old ∗
    "Hbl" ∷ ownBufferList bl γ.recovery.buffer v.pins)

/-- `tm` is a transaction manager. -/
def isTransactionMgr (tm : Loc) (γ : TxNames) : IProp GF :=
  iprop(∃ (fm lm bm lt mu : Loc) (dir logfile : GoString) (γm : internal.sync.LockNames),
    "#fm" ∷ tm.[TransactionMgr, go!"fm"] ↦□ fm ∗
    "#lm" ∷ tm.[TransactionMgr, go!"lm"] ↦□ lm ∗
    "#bm" ∷ tm.[TransactionMgr, go!"bm"] ↦□ bm ∗
    "#locktbl" ∷ tm.[TransactionMgr, go!"locktbl"] ↦□ lt ∗
    "#mu" ∷ tm.[TransactionMgr, go!"mu"] ↦□ mu ∗
    "#HisFm" ∷ isFileMgr fm dir ∗
    "#Hrec" ∷ isRecovery lm bm γ.recovery dir logfile ∗
    "#Hlt" ∷ isLockTable lt γ.locks (lockResource γ) ∗
    "#Hlockable" ∷ inv txN (lockableInv γ) ∗
    "#Hmu" ∷ sync.isMutex γm mu iprop(∃ n : w64, tm.[TransactionMgr, go!"lastTxnum"] ↦ n ∗
      ownNumbers γ.recovery (uint.nat n + 1)))

instance (γ : TxNames) (blk : BlockId) : Persistent (isLockable (GF := GF) γ blk) := by
  unfold isLockable; infer_instance
instance (γ : TxNames) (blk : BlockId) : Timeless (isLockable (GF := GF) γ blk) := by
  unfold isLockable; infer_instance
instance (γ : BufferNames) (blk : BlockId) : Timeless (isBlock (GF := GF) γ blk) := by
  unfold isBlock; infer_instance
instance (γ : TxNames) (blk : BlockId) : Persistent (isDatabaseBlock (GF := GF) γ blk) := by
  unfold isDatabaseBlock; infer_instance
instance (γ : TxNames) (blk : BlockId) : Timeless (isDatabaseBlock (GF := GF) γ blk) := by
  unfold isDatabaseBlock; infer_instance
instance (γ : TxNames) (f : GoString) : Persistent (isDatabaseFile (GF := GF) γ f) := by
  unfold isDatabaseFile; infer_instance
instance (γ : TxNames) (f : GoString) : Timeless (isDatabaseFile (GF := GF) γ f) := by
  unfold isDatabaseFile; infer_instance
instance (γ : TxNames) (blk : BlockId) (q : Qp) (c : DiskBlock) :
    Timeless (ownBlockPart (GF := GF) γ blk q c) := by unfold ownBlockPart; infer_instance
instance (γ : TxNames) (f : GoString) (q : Qp) (n : Nat) :
    Timeless (ownSizePart (GF := GF) γ f q n) := by unfold ownSizePart; infer_instance
instance (γ : TxNames) (db : Database) : Timeless (ownDatabase (GF := GF) γ db) := by
  unfold ownDatabase; infer_instance
instance (tm : Loc) (γ : TxNames) : Persistent (isTransactionMgr (GF := GF) tm γ) := by
  unfold isTransactionMgr; infer_instance

/-! ## What the locks protect can be divided -/

theorem ownBlockPart_divide {γ : TxNames} {blk : BlockId} {q1 q2 : Qp} {c : DiskBlock} :
    ownBlockPart (GF := GF) γ blk (q1 + q2) c ⊣⊢ ownBlockPart γ blk q1 c ∗ ownBlockPart γ blk q2 c := by
  have h := (ghostMapElem_fractional (GF := GF) blk γ.blocks c).fractional q1 q2
  unfold ownBlockPart
  constructor
  · iintro ⟨H1, H2, %hlen⟩
    icases ownContents_divide.1 $$ H1 with ⟨H1, H1'⟩
    icases h.1 $$ H2 with ⟨H2, H2'⟩
    iframe H1 H1' H2 H2'
    ipureintro; exact ⟨hlen, hlen⟩
  · iintro ⟨⟨H1, H2, %hlen⟩, H1', H2', -⟩
    isplitl [H1 H1']
    · iapply ownContents_divide.2; iframe
    isplitl
    · iapply h.2; iframe
    · ipureintro; exact hlen

theorem ownBlockPart_agree {γ : TxNames} {blk : BlockId} {q1 q2 : Qp} {c1 c2 : DiskBlock} :
    ⊢ ownBlockPart (GF := GF) γ blk q1 c1 -∗ ownBlockPart γ blk q2 c2 -∗ ⌜c1 = c2⌝ := by
  unfold ownBlockPart
  iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply ghostMapElem_agree $$ H1 H2

theorem ownSizePart_divide {γ : TxNames} {f : GoString} {q1 q2 : Qp} {n : Nat} :
    ownSizePart (GF := GF) γ f (q1 + q2) n ⊣⊢ ownSizePart γ f q1 n ∗ ownSizePart γ f q2 n := by
  have h1 := (ghostMapElem_fractional (GF := GF) f γ.recovery.buffer.sizes n).fractional q1 q2
  have h2 := (ghostMapElem_fractional (GF := GF) f γ.sizes n).fractional q1 q2
  unfold ownSizePart ownSize
  constructor
  · iintro ⟨H1, H2, #H3⟩
    icases h1.1 $$ H1 with ⟨H1, H1'⟩
    icases h2.1 $$ H2 with ⟨H2, H2'⟩
    iframe H1 H1' H2 H2' H3
  · iintro ⟨⟨H1, H2, #H3⟩, H1', H2', -⟩
    isplitl [H1 H1']
    · iapply h1.2; iframe
    isplitl
    · iapply h2.2; iframe
    · iexact H3

theorem ownSizePart_agree {γ : TxNames} {f : GoString} {q1 q2 : Qp} {n1 n2 : Nat} :
    ⊢ ownSizePart (GF := GF) γ f q1 n1 -∗ ownSizePart γ f q2 n2 -∗ ⌜n1 = n2⌝ := by
  unfold ownSizePart
  iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply ghostMapElem_agree $$ H1 H2

instance (γ : TxNames) : LockResource (GF := GF) (lockResource γ) where
  timeless blk q := by unfold lockResource; split <;> infer_instance
  divide blk q1 q2 := by
    unfold lockResource
    split
    · constructor
      · iintro ⟨%n, H⟩
        icases ownSizePart_divide.1 $$ H with ⟨H1, H2⟩
        isplitl [H1]
        · iexists n; iexact H1
        · iexists n; iexact H2
      · iintro ⟨⟨%n, H1⟩, %n', H2⟩
        ihave %e := ownSizePart_agree $$ H1 H2
        subst e
        iexists n
        iapply ownSizePart_divide.2
        iframe H1 H2
    · constructor
      · iintro ⟨%c, H⟩
        icases ownBlockPart_divide.1 $$ H with ⟨H1, H2⟩
        isplitl [H1]
        · iexists c; iexact H1
        · iexists c; iexact H2
      · iintro ⟨⟨%c, H1⟩, %c', H2⟩
        ihave %e := ownBlockPart_agree $$ H1 H2
        subst e
        iexists c
        iapply ownBlockPart_divide.2
        iframe H1 H2
  exclusive blk q := by
    have h1 : ¬ (1 : Qp).val < 1 := by have : (1 : Qp).val = 1 := rfl; grind
    unfold lockResource
    split
    · unfold ownSizePart
      iintro ⟨⟨%n, -, H1, -⟩, %n', -, H2, -⟩
      ihave %h := ghostMapElem_valid_2 $$ H1 H2
      exact absurd (DFrac.valid_own_op h.1) h1
    · unfold ownBlockPart
      iintro ⟨⟨%n, -, H1, -⟩, %n', -, H2, -⟩
      ihave %h := ghostMapElem_valid_2 $$ H1 H2
      exact absurd (DFrac.valid_own_op h.1) h1

end defs

end github_com.iasakura.verified_simple_db.simpledb.tx

end Perennial
