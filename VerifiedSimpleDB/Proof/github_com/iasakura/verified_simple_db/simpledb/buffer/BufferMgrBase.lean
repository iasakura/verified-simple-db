/-
The ghost state and the invariants of a `BufferMgr`.

What its clients see (`γ : BufferNames` names the ghost state of one manager):

* `isBufferMgr bm γ dir logfile` (persistent): `bm` is a buffer manager of the files of the
  directory `dir` but the log file `logfile`;
* `ownBlock γ blk q h`: the versions of the block `blk` are `h`. Like a points-to, a fraction
  `q` is enough to read `blk`, and `1` is needed to change it;
* `isFlushed γ blk h` (persistent): the block `blk` was written to disk when its versions were
  `h`. Since then, the disk holds the last version of `h` or a later one;
* `isBlock γ blk` (persistent): `blk` is a block of the files;
* `ownPin γ b blk`: one pin of the buffer `b`, which is assigned to `blk`.

Who owns what. `NewBufferMgr` takes the `1/2` of the files that `FileMgr` leaves to its
callers.

* The invariant `bufferDiskInv` holds the `1/2` of the files, at every step of the program. It
  says that what the disk holds is the last version that was written to it, that this is a version
  of the block, and that the log records that it needs are on disk.
* The invariant of the mutex `mu` (`ownBufferMgr`) holds the buffers.
* Both have one half of the versions of all the blocks (`γ.blocks`), and one half of the list of the
  writes (`γ.flushed`). So the thread that holds `mu` knows that no other thread changes a block or
  writes one to disk.
-/
module

public import Perennial.Golang.Theory.Unsafe
public import Perennial.Proof.sync.Results
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.buffer

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log

/-- The ghost names of a buffer manager. -/
structure BufferNames where
  /-- The names of the log manager that it flushes. -/
  log : LogNames
  /-- The versions of each block (`BlockHistory`). -/
  blocks : GName
  /-- The writes of blocks to disk (`List FlushedBlock`). -/
  flushed : GName
  /-- The block of each buffer. The pins of the buffer divide its ownership. -/
  pins : GName
  /-- The number of blocks of each file (`GMap GoString Nat`). -/
  sizes : GName

def bufN : Namespace := nroot .@ "simpledb.buffer"

/-- The part of the ownership of a buffer's block that one pin has. -/
def pinFrac : Qp := ⟨1 / 2 ^ 64, by decide +kernel⟩

/-- The part that is left when the buffer has `n` pins. -/
def unpinnedFrac (n : Nat) : Qp :=
  if h : n < 2 ^ 64 then ⟨(2 ^ 64 - n) / 2 ^ 64, by
    have : (n : Rat) < 2 ^ 64 := by exact_mod_cast h
    grind⟩ else 1

theorem unpinnedFrac_zero : unpinnedFrac 0 = 1 := by
  apply Subtype.ext; simp [unpinnedFrac]; decide +kernel

theorem unpinnedFrac_succ {n : Nat} (h : n + 1 < 2 ^ 64) :
    unpinnedFrac n = unpinnedFrac (n + 1) + pinFrac := by
  apply Subtype.ext
  have h' : n < 2 ^ 64 := by omega
  simp only [unpinnedFrac, dite_eq_left h, dite_eq_left h', pinFrac]
  show _ = _ + _
  push_cast
  grind

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

/-- The versions of the block `blk` are `h`. -/
def ownBlock (γ : BufferNames) (blk : BlockId) (q : Qp) (h : BlockHistory) : IProp GF :=
  ghostMapElem γ.blocks blk (.own q) h

instance (γ : BufferNames) (blk : BlockId) (q : Qp) (h : BlockHistory) :
    Timeless (ownBlock (GF := GF) γ blk q h) := by unfold ownBlock; infer_instance

/-- The block `blk` was written to disk when its versions were `h`. -/
def isFlushed (γ : BufferNames) (blk : BlockId) (h : BlockHistory) : IProp GF :=
  iprop(∃ i : Nat, monoListIdxOwn γ.flushed i ((blk, h) : FlushedBlock))

instance (γ : BufferNames) (blk : BlockId) (h : BlockHistory) :
    Persistent (isFlushed (GF := GF) γ blk h) := by unfold isFlushed; infer_instance

/-- `blk` is a block of the files. -/
def isBlock (γ : BufferNames) (blk : BlockId) : IProp GF :=
  iprop(∃ h : BlockHistory, isFlushed γ blk h)

instance (γ : BufferNames) (blk : BlockId) :
    Persistent (isBlock (GF := GF) γ blk) := by unfold isBlock; infer_instance

/-- The file `f` has `n` blocks. `q = 1` is needed to add a block to it. -/
def ownSize (γ : BufferNames) (f : GoString) (q : Qp) (n : Nat) : IProp GF :=
  ghostMapElem γ.sizes f (.own q) n

instance (γ : BufferNames) (f : GoString) (q : Qp) (n : Nat) :
    Timeless (ownSize (GF := GF) γ f q n) := by unfold ownSize; infer_instance

/-- What holds at every step of the program: what the disk holds of each block (`OnDisk`), which is
a version of the block (`Written`), the records needed by the versions that were written to disk
are on disk, and the files have as many blocks as `γ.sizes` says. -/
def bufferDiskInv (γ : BufferNames) (dir logfile : GoString) : IProp GF :=
  iprop(∃ (d : DiskState) (flushed : List FlushedBlock) (blocks : GMap BlockId BlockHistory)
      (sizes : GMap GoString Nat),
    "Hfiles" ∷ diskFiles gooseDiskGS (Qp.half 1) d (dataFile dir logfile) ∗
    "%Hdisk" ∷ ⌜OnDisk dir logfile d flushed⌝ ∗
    "%Hwritten" ∷ ⌜Written flushed blocks⌝ ∗
    "#Hlogs" ∷ ([∗list] f ∈ flushed, [∗list] v ∈ f.2, isDurable γ.log v.log) ∗
    "Hflushed" ∷ monoListAuthOwn γ.flushed (Qp.half 1) flushed ∗
    "Hblocks" ∷ ghostMapAuth γ.blocks (Qp.half 1) blocks ∗
    "%Hlengths" ∷ ⌜SizesOnDisk dir logfile d sizes⌝ ∗
    "Hsizes" ∷ ghostMapAuth γ.sizes 1 sizes)

instance (γ : BufferNames) (dir logfile : GoString) :
    Timeless (bufferDiskInv (GF := GF) γ dir logfile) := by
  unfold bufferDiskInv isDurable; infer_instance

/-- The fields of the buffer `b` that do not change, `p` being its page. -/
def isBuffer (b : Loc) (γ : BufferNames) (dir logfile : GoString) (p : Loc) : IProp GF :=
  iprop(∃ (fm lm : Loc),
    "#fm" ∷ b.[Buffer, go!"fm"] ↦□ fm ∗
    "#lm" ∷ b.[Buffer, go!"lm"] ↦□ lm ∗
    "#contents" ∷ b.[Buffer, go!"contents"] ↦□ p ∗
    "#HisFm" ∷ isFileMgr fm dir ∗
    "#HisLm" ∷ isLogMgr lm γ.log dir logfile ∗
    "#Hinv" ∷ inv bufN (bufferDiskInv γ dir logfile))

instance (b : Loc) (γ : BufferNames) (dir logfile : GoString) (p : Loc) :
    Persistent (isBuffer (GF := GF) b γ dir logfile p) := by unfold isBuffer; infer_instance

/-- The memory of the buffer `s`. -/
def ownBufferMem (γ : BufferNames) (dir logfile : GoString) (s : BufferState) : IProp GF :=
  iprop(∃ (p : Loc) (blk : BlockId),
    "#Hfields" ∷ isBuffer s.ptr γ dir logfile p ∗
    "Hassigned" ∷ s.ptr.[Buffer, go!"assigned"] ↦ s.blk.isSome ∗
    "Hblk" ∷ s.ptr.[Buffer, go!"blk"] ↦ blk ∗
    "%Hblkeq" ∷ ⌜∀ blk', s.blk = some blk' → blk = blk'⌝ ∗
    "Hpins" ∷ s.ptr.[Buffer, go!"pins"] ↦ W64 s.pins ∗
    "Htxnum" ∷ s.ptr.[Buffer, go!"txnum"] ↦ s.txnum ∗
    "Hlsn" ∷ s.ptr.[Buffer, go!"lsn"] ↦ s.lsn ∗
    "Hpage" ∷ ownPage p s.page ∗
    "#Hlog" ∷ (⌜s.txnum = W64 0⌝ ∨ isLSN γ.log s.lsn s.log))

/-- The buffer `s`, with the part of the ownership of its block that its pins leave. -/
def ownBuffer (γ : BufferNames) (dir logfile : GoString) (s : BufferState) : IProp GF :=
  iprop("Hmem" ∷ ownBufferMem γ dir logfile s ∗
    "Hunpinned" ∷ ghostMapElem γ.pins s.ptr (.own (unpinnedFrac s.pins)) s.blk)

/-- The map from the buffers `bufs` to their blocks. -/
def ownPinned (γ : BufferNames) (bufs : List Loc) : IProp GF :=
  iprop(∃ pinned : GMap Loc (Option BlockId), ghostMapAuth γ.pins 1 pinned ∗
    ⌜∀ b blk, pinned !! b = some blk → b ∈ bufs⌝)

/-- What the mutex protects, in the state `σ`. `bufs` are the buffers of the pool. -/
def ownBufferMgr (bm : Loc) (γ : BufferNames) (dir logfile : GoString) (bufs : List Loc)
    (σ : BufferMgrState) : IProp GF :=
  iprop("Hbufs" ∷ ([∗list] s ∈ σ.bufs, ownBuffer γ dir logfile s) ∗
    "%Hptrs" ∷ ⌜σ.bufs.map (·.ptr) = bufs⌝ ∗
    "Havail" ∷ bm.[BufferMgr, go!"numAvailable"] ↦ W64 σ.available ∗
    "Hblocks" ∷ ghostMapAuth γ.blocks (Qp.half 1) σ.blocks ∗
    "Hflushed" ∷ monoListAuthOwn γ.flushed (Qp.half 1) σ.flushed ∗
    "Hpinned" ∷ ownPinned γ bufs)

/-- `bufs` are the buffers of `bm`. -/
def isBufferPool (bm : Loc) (bufs : List Loc) : IProp GF :=
  iprop(∃ pool : GoSlice,
    "#bufferpool" ∷ bm.[BufferMgr, go!"bufferpool"] ↦□ pool ∗
    "#Hbufferpool" ∷ pool ↦*□ bufs ∗
    "%Hnull" ∷ ⌜∀ b ∈ bufs, b ≠ null⌝)

instance (bm : Loc) (bufs : List Loc) : Persistent (isBufferPool (GF := GF) bm bufs) := by
  unfold isBufferPool; infer_instance

/-- The mutex `mu` of `bm`, whose buffers are `bufs`. -/
def isBufferLock (γm : internal.sync.LockNames) (mu bm : Loc) (γ : BufferNames)
    (dir logfile : GoString) (bufs : List Loc) : IProp GF :=
  sync.isMutex γm mu iprop(∃ σ : BufferMgrState, ⌜σ.Wf⌝ ∗ ownBufferMgr bm γ dir logfile bufs σ)

instance (γm : internal.sync.LockNames) (mu bm : Loc) (γ : BufferNames) (dir logfile : GoString)
    (bufs : List Loc) : Persistent (isBufferLock (GF := GF) γm mu bm γ dir logfile bufs) := by
  unfold isBufferLock; infer_instance

/-- The mutex `mu` as a `sync.Locker`. -/
abbrev mutexLocker (mu : Loc) : GoInterfaceOk :=
  interface.mk (go.GoType.PointerType sync.Mutex.ty) #mu

/-- `bm` is a buffer manager of the files of the directory `dir` but the log file `logfile`. -/
def isBufferMgr (bm : Loc) (γ : BufferNames) (dir logfile : GoString) : IProp GF :=
  iprop(∃ (mu cond : Loc) (bufs : List Loc) (maxWait : w64) (γm : internal.sync.LockNames)
      (fm : Loc),
    "#mu" ∷ bm.[BufferMgr, go!"mu"] ↦□ mu ∗
    "#unpinned" ∷ bm.[BufferMgr, go!"unpinned"] ↦□ cond ∗
    "#maxWait" ∷ bm.[BufferMgr, go!"maxWait"] ↦□ maxWait ∗
    "#fm" ∷ bm.[BufferMgr, go!"fm"] ↦□ fm ∗
    "#HisFm" ∷ isFileMgr fm dir ∗
    "#Hcond" ∷ sync.isCond cond (mutexLocker mu) ∗
    "#Hpool" ∷ isBufferPool bm bufs ∗
    "#Hmus" ∷ ([∗list] b ∈ bufs, b.[Buffer, go!"mu"] ↦□ mu) ∗
    "#Hlock" ∷ isBufferLock γm mu bm γ dir logfile bufs ∗
    "#Hinv" ∷ inv bufN (bufferDiskInv γ dir logfile))

set_option synthInstance.maxSize 256 in
instance (bm : Loc) (γ : BufferNames) (dir logfile : GoString) :
    Persistent (isBufferMgr (GF := GF) bm γ dir logfile) := by
  unfold isBufferMgr; infer_instance

/-- One pin of the buffer `b`, which is assigned to the block `blk`. -/
def ownPin (γ : BufferNames) (b : Loc) (blk : BlockId) : IProp GF :=
  iprop(∃ (bm : Loc) (dir logfile : GoString) (mu : Loc) (bufs : List Loc)
      (γm : internal.sync.LockNames),
    "#bmu" ∷ b.[Buffer, go!"mu"] ↦□ mu ∗
    "#Hlock" ∷ isBufferLock γm mu bm γ dir logfile bufs ∗
    "Hpin" ∷ ghostMapElem γ.pins b (.own pinFrac) (some blk))

/-! ## Opening the invariants -/

/-- Two LSNs: the one that is not larger stands for fewer records. -/
theorem isLSN_prefix (γ : LogNames) (lsn1 lsn2 : w64) (rs1 rs2 : List Record)
    (h : uint.nat lsn1 ≤ uint.nat lsn2) :
    ⊢ isLSN (GF := GF) γ lsn1 rs1 -∗ isLSN γ lsn2 rs2 -∗ ⌜rs1 <+: rs2⌝ := by
  iintro #H1 #H2
  ihave %Hlen := isLSN_mono γ lsn1 lsn2 rs1 rs2 h $$ H1 H2
  ihave #L1 := isLSN_records $$ H1
  ihave #L2 := isLSN_records $$ H2
  ihave %Hp := mono_list_lb_valid $$ L1 L2
  ipureintro
  rcases Hp with Hp | Hp
  · exact Hp
  · rw [Hp.eq_of_length_le Hlen]; exact List.prefix_rfl

/-- The buffer at `i`, and what gives the whole state back after a change of it. -/
theorem ownBufferMgr_open {bm : Loc} {γ : BufferNames} {dir logfile : GoString} {bufs : List Loc}
    {σ : BufferMgrState} {i : Nat} {s : BufferState} (hi : σ.bufs[i]? = some s) :
    ownBufferMgr (GF := GF) bm γ dir logfile bufs σ ⊢ ⌜s.ptr ∈ bufs⌝ ∗
      ownBuffer γ dir logfile s ∗ bm.[BufferMgr, go!"numAvailable"] ↦ W64 σ.available ∗
      ghostMapAuth γ.blocks (Qp.half 1) σ.blocks ∗ monoListAuthOwn γ.flushed (Qp.half 1) σ.flushed ∗
      ownPinned γ bufs ∗
      ∀ (σ' : BufferMgrState) (s' : BufferState) (n : w64) (blocks : GMap BlockId BlockHistory)
        (flushed : List FlushedBlock),
        ⌜σ'.bufs = σ.bufs.set i s' ∧ s'.ptr = s.ptr ∧ W64 σ'.available = n ∧ σ'.blocks = blocks ∧
          σ'.flushed = flushed⌝ -∗ ownBuffer γ dir logfile s' -∗
        bm.[BufferMgr, go!"numAvailable"] ↦ n -∗ ghostMapAuth γ.blocks (Qp.half 1) blocks -∗
        monoListAuthOwn γ.flushed (Qp.half 1) flushed -∗ ownPinned γ bufs -∗
        ownBufferMgr bm γ dir logfile bufs σ' := by
  unfold ownBufferMgr
  iintro H
  iNamed H
  icases BigSepL.bigSepL_insert_acc hi $$ Hbufs with ⟨Hb, Hbufs⟩
  iframe Hb Havail Hblocks Hflushed Hpinned
  isplitr
  · ipureintro
    rw [← Hptrs]
    exact List.mem_map_of_mem (List.mem_of_getElem? hi)
  iintro %σ' %s' %n %blocks %flushed %H Hb Havail Hblocks Hflushed Hpinned
  obtain ⟨h1, h2, rfl, rfl, rfl⟩ := H
  rw [h1]
  iframe Havail Hblocks Hflushed Hpinned
  isplitl
  · iapply Hbufs $$ Hb
  · ipureintro
    rw [List.map_set, h2, ← Hptrs]
    refine List.ext_getElem? fun j => ?_
    by_cases e : i = j
    · subst e
      have := (List.getElem?_eq_some_iff.mp hi).1
      rw [List.getElem?_set_self (by simpa using this), List.getElem?_map, hi]; rfl
    · rw [List.getElem?_set_ne e]

/-- The buffer at `i`, for reading. -/
theorem ownBufferMgr_get {bm : Loc} {γ : BufferNames} {dir logfile : GoString} {bufs : List Loc}
    {σ : BufferMgrState} {i : Nat} {s : BufferState} (hi : σ.bufs[i]? = some s) :
    ownBufferMgr (GF := GF) bm γ dir logfile bufs σ ⊢ ownBuffer γ dir logfile s ∗
      (ownBuffer γ dir logfile s -∗ ownBufferMgr bm γ dir logfile bufs σ) := by
  iintro H
  icases ownBufferMgr_open hi $$ H with ⟨-, $, Havail, Hblocks, Hflushed, Hpinned, H⟩
  iintro Hb
  iapply H $$ %σ %s %_ %_ %_ [] Hb Havail Hblocks Hflushed Hpinned
  ipureintro; exact ⟨(set_self hi).symm, rfl, rfl, rfl, rfl⟩

theorem ownBufferMgr_ptrs {bm : Loc} {γ : BufferNames} {dir logfile : GoString} {bufs : List Loc}
    {σ : BufferMgrState} :
    ownBufferMgr (GF := GF) bm γ dir logfile bufs σ ⊢ ⌜σ.bufs.map (·.ptr) = bufs⌝ := by
  unfold ownBufferMgr
  iintro H
  iNamed H
  ipureintro; exact Hptrs

/-- The parts of a buffer. -/
theorem ownBuffer_open (γ : BufferNames) (dir logfile : GoString) (s : BufferState) :
    ownBuffer (GF := GF) γ dir logfile s ⊣⊢ ∃ (p : Loc) (blk : BlockId),
      isBuffer s.ptr γ dir logfile p ∗ ⌜∀ blk', s.blk = some blk' → blk = blk'⌝ ∗
      (⌜s.txnum = W64 0⌝ ∨ isLSN γ.log s.lsn s.log) ∗
      s.ptr.[Buffer, go!"assigned"] ↦ s.blk.isSome ∗ s.ptr.[Buffer, go!"blk"] ↦ blk ∗
      s.ptr.[Buffer, go!"pins"] ↦ W64 s.pins ∗ s.ptr.[Buffer, go!"txnum"] ↦ s.txnum ∗
      s.ptr.[Buffer, go!"lsn"] ↦ s.lsn ∗ ownPage p s.page ∗
      ghostMapElem γ.pins s.ptr (.own (unpinnedFrac s.pins)) s.blk := by
  unfold ownBuffer ownBufferMem
  constructor
  · iintro H
    iNamed H
    icases Hmem with ⟨%p, %blk, Hmem⟩
    iNamed Hmem
    iexists p, blk
    iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
    ipureintro; exact Hblkeq
  · iintro ⟨%p, %blk, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk, Hpins, Htxnum, Hlsn, Hpage,
      Hunpinned⟩
    iframe Hunpinned
    iexists p, blk
    iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage
    ipureintro; exact Hblkeq

/-- The persistent fields of a buffer. -/
theorem isBuffer_open (b : Loc) (γ : BufferNames) (dir logfile : GoString) (p : Loc) :
    isBuffer (GF := GF) b γ dir logfile p ⊢ ∃ (fm lm : Loc), b.[Buffer, go!"fm"] ↦□ fm ∗
      b.[Buffer, go!"lm"] ↦□ lm ∗ b.[Buffer, go!"contents"] ↦□ p ∗ isFileMgr fm dir ∗
      isLogMgr lm γ.log dir logfile ∗ inv bufN (bufferDiskInv γ dir logfile) := by
  unfold isBuffer
  iintro #H
  icases H with ⟨%fm, %lm, H⟩
  iNamed H
  iexists fm, lm
  iframe #

/-- A pinned buffer is a buffer of the pool, and assigned to the block of the pin. -/
theorem ownBufferMgr_pin {bm : Loc} {γ : BufferNames} {dir logfile : GoString} {bufs : List Loc}
    {σ : BufferMgrState} {b : Loc} {blk : BlockId} :
    ⊢ ownBufferMgr (GF := GF) bm γ dir logfile bufs σ -∗
      ghostMapElem γ.pins b (.own pinFrac) (some blk) -∗
      ⌜∃ (i : Nat) (s : BufferState), σ.bufs[i]? = some s ∧ s.ptr = b ∧ s.blk = some blk ∧
        0 < s.pins⌝ := by
  unfold ownBufferMgr ownPinned
  iintro H Hpin
  iNamed H
  icases Hpinned with ⟨%pinned, Hpinned, %Hdom⟩
  ihave %Hlk := ghost_map_lookup $$ Hpinned Hpin
  have hmem := Hdom _ _ Hlk
  rw [← Hptrs] at hmem
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  icases BigSepL.bigSepL_lookup_acc hi $$ Hbufs with ⟨Hb, -⟩
  unfold ownBuffer
  iNamed Hb
  ihave %Hv := ghostMapElem_valid_2 $$ Hunpinned Hpin
  ipureintro
  obtain ⟨hv, hb⟩ := Hv
  refine ⟨i, s, hi, rfl, hb, Nat.pos_of_ne_zero fun h0 => ?_⟩
  rw [h0, unpinnedFrac_zero] at hv
  exact absurd (DFrac.valid_own_op hv) (by have : (1 : Qp).val = 1 := rfl; grind)

/-- The versions of blocks are those in the state. -/
theorem ownBufferMgr_blocks {bm : Loc} {γ : BufferNames} {dir logfile : GoString}
    {bufs : List Loc} {σ : BufferMgrState} {q : Qp} (l : List (BlockId × BlockHistory)) :
    ⊢ ownBufferMgr (GF := GF) bm γ dir logfile bufs σ -∗
      ([∗list] m ∈ l, ownBlock γ m.1 q m.2) -∗
      ⌜∀ m ∈ l, σ.blocks !! m.1 = some m.2⌝ := by
  induction l with
  | nil => iintro - -; ipureintro; exact fun _ h => absurd h List.not_mem_nil
  | cons m l ih =>
    iintro HR H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hm, Hl⟩
    ihave %hl := ih $$ HR Hl
    unfold ownBufferMgr ownBlock
    iNamed HR
    ihave %hm := ghost_map_lookup $$ Hblocks Hm
    ipureintro
    intro m' h
    rcases List.mem_cons.mp h with rfl | h
    · exact hm
    · exact hl _ h

theorem ownBufferMgr_isFlushed {bm : Loc} {γ : BufferNames} {dir logfile : GoString}
    {bufs : List Loc} {σ : BufferMgrState} {l : List (BlockId × BlockHistory)}
    (h : ∀ m ∈ l, (m.1, m.2) ∈ σ.flushed) :
    ownBufferMgr (GF := GF) bm γ dir logfile bufs σ ⊢ [∗list] m ∈ l, isFlushed γ m.1 m.2 := by
  have key : iprop(□ monoListLbOwn (GF := GF) γ.flushed σ.flushed) ⊢
      [∗list] m ∈ l, isFlushed γ m.1 m.2 := BigSepL.bigSepL_intro fun k m hk => by
    iintro #H
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (h _ (List.mem_of_getElem? hk))
    unfold isFlushed
    iexists i
    iapply monoListIdxOwn_get i _ hi $$ H
  unfold ownBufferMgr
  iintro H
  iNamed H
  ihave #Hlb := monoListLbOwn_get $$ Hflushed
  iapply key
  imodintro
  iexact Hlb

/-- The file `f`, whose size is known, for one step. -/
theorem ownSize_file {bm : Loc} {γ : BufferNames} {dir logfile f : GoString} {q : Qp} {n : Nat} :
    ⊢ isBufferMgr (GF := GF) bm γ dir logfile -∗ ownSize γ f q n ={⊤, ∅}=∗
      ∃ bs : DiskFile, ⌜bs.length = n⌝ ∗ filePath dir f d↦{½} bs ∗
        (filePath dir f d↦{½} bs ={∅, ⊤}=∗ ownSize γ f q n) := by
  unfold isBufferMgr
  iintro H Hsize
  icases H with ⟨%mu, %cond, %bufs, %maxWait, %γm, %fm, H⟩
  iNamed H
  imod inv_acc_timeless (E := ⊤) (N := bufN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold bufferDiskInv ownSize
  icases HI with ⟨%d, %flushed, %blocks, %sizes, HI⟩
  iNamedSuffix HI "_i"
  ihave %Hn := ghost_map_lookup $$ Hsizes_i Hsize
  obtain ⟨hD, hn⟩ := Hlengths_i _ _ Hn
  icases (diskFiles_take _ _ d _ _ hD).1 $$ Hfiles_i with ⟨Hfile, Hfiles_i⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _
  iframe Hfile
  isplitr
  · ipureintro; exact hn
  iintro Hfile
  imod Hmask
  ihave Hfiles_i := (diskFiles_take _ _ d _ _ hD).2 $$ [$Hfile $Hfiles_i]
  imod HcloseI $$ [Hfiles_i Hflushed_i Hblocks_i Hsizes_i]
  · iexists d, _, _, _
    iframe Hfiles_i Hflushed_i Hlogs_i Hblocks_i Hsizes_i
    ipureintro; exact ⟨Hdisk_i, Hwritten_i, Hlengths_i⟩
  imodintro
  iexact Hsize

/-- The block `blk` gets a new version. -/
theorem bufferDiskInv_change {γ : BufferNames} {dir logfile : GoString}
    {blocks : GMap BlockId BlockHistory} {blk : BlockId} {h : BlockHistory} (v : BlockVersion) :
    ⊢ bufferDiskInv (GF := GF) γ dir logfile -∗ ghostMapAuth γ.blocks (Qp.half 1) blocks -∗
      ownBlock γ blk 1 h ==∗
      bufferDiskInv γ dir logfile ∗
      ghostMapAuth γ.blocks (Qp.half 1) (blocks.insert blk (h ++ [v])) ∗
      ownBlock γ blk 1 (h ++ [v]) := by
  unfold bufferDiskInv ownBlock
  iintro ⟨%d, %flushed, %blocks', %sizes, HI⟩ Hblocks Hblock
  iNamedSuffix HI "_i"
  ihave %Heq := ghostMapAuth_agree $$ Hblocks Hblocks_i
  subst Heq
  ihave %Hlk := ghost_map_lookup $$ Hblocks Hblock
  ihave Hblocks := (ghostMapAuth_halves _ _).2 $$ [$Hblocks $Hblocks_i]
  imod ghost_map_update (h ++ [v]) $$ Hblocks Hblock with ⟨Hblocks, Hblock⟩
  icases (ghostMapAuth_halves _ _).1 $$ Hblocks with ⟨Hblocks, Hblocks_i⟩
  imodintro
  iframe Hblock
  isplitl [Hfiles_i Hflushed_i Hblocks_i Hsizes_i]
  · iexists d, flushed, _, sizes
    iframe Hfiles_i Hlogs_i Hflushed_i Hblocks_i Hsizes_i
    ipureintro
    exact ⟨Hdisk_i, Hwritten_i.change Hlk v, Hlengths_i⟩
  · iexact Hblocks

/-- A buffer without pins can change its block. -/
theorem ownPinned_update {γ : BufferNames} {bufs : List Loc} {b : Loc} {blk : Option BlockId}
    (blk' : Option BlockId) :
    ⊢ ownPinned (GF := GF) γ bufs -∗ ghostMapElem γ.pins b (.own 1) blk ==∗
      ownPinned γ bufs ∗ ghostMapElem γ.pins b (.own 1) blk' := by
  unfold ownPinned
  iintro ⟨%pinned, H, %Hdom⟩ Hb
  ihave %Hlk := ghost_map_lookup $$ H Hb
  imod ghost_map_update blk' $$ H Hb with ⟨H, Hb⟩
  imodintro
  iframe Hb
  iexists _
  iframe H
  ipureintro
  intro b' v hb'
  rw [GMap.lookup_insert_eq_iff] at hb'
  split at hb'
  · rename_i e; exact e ▸ Hdom _ _ Hlk
  · exact Hdom _ _ hb'

/-- Once the log is on disk up to the LSN of a modified buffer, all the records that the versions
of its block need are on disk. -/
theorem isDurable_versions {γ : BufferNames} {s : BufferState} {blk : BlockId} {h : BlockHistory}
    {flushed : List FlushedBlock} (Hs : s.Holds blk h flushed) (ht : s.txnum ≠ W64 0) :
    ⊢ isDurable (GF := GF) γ.log s.log -∗
      ([∗list] f ∈ flushed, [∗list] v ∈ f.2, isDurable γ.log v.log) -∗
      [∗list] v ∈ h, isDurable γ.log v.log := by
  have key : iprop(□ (isDurable (GF := GF) γ.log s.log ∗
      [∗list] f ∈ flushed, [∗list] v ∈ f.2, isDurable γ.log v.log)) ⊢
      [∗list] v ∈ h, isDurable γ.log v.log := BigSepL.bigSepL_intro fun k v hk => by
    iintro #H
    icases H with ⟨H1, H2⟩
    rcases Hs.log ht v (List.mem_of_getElem? hk) with hp | ⟨h', hf, hv⟩
    · unfold isDurable
      iapply monoListLbOwn_le _ hp $$ H1
    · ihave H2 := BigSepL.bigSepL_mem hf $$ H2
      iapply BigSepL.bigSepL_mem hv $$ H2
  iintro #H1 #H2
  iapply key
  imodintro
  iframe #

/-- The LSN of a buffer after a change. -/
theorem isLSN_modify {γ : LogNames} {s : BufferState} (b : DiskBlock) (t : w64) {lsn : w64}
    {rs : List Record} (h0 : s.txnum = W64 0 → s.lsn = W64 0) :
    ⊢ (⌜s.txnum = W64 0⌝ ∨ isLSN (GF := GF) γ s.lsn s.log) -∗ isLSN γ lsn rs -∗
      isLSN γ (s.modify b t lsn rs).lsn (s.modify b t lsn rs).log ∗
      ⌜s.txnum ≠ W64 0 →
        if uint.nat s.lsn < uint.nat lsn then s.log <+: rs else rs <+: s.log⌝ := by
  iintro #Hs #Hl
  by_cases h : s.txnum = W64 0
  · have e : (s.modify b t lsn rs).lsn = lsn := by
      simp only [BufferState.modify, h0 h]
      split
      · rfl
      · word
    have e' : (s.modify b t lsn rs).log = rs := by simp [BufferState.modify, h]
    rw [e, e']
    iframe Hl
    ipureintro; exact fun h' => absurd h h'
  · icases Hs with (%h' | Hs)
    · exact absurd h' h
    by_cases hc : uint.nat s.lsn < uint.nat lsn
    · ihave %Hp := isLSN_prefix γ _ _ _ _ (Nat.le_of_lt hc) $$ Hs Hl
      simp only [BufferState.modify, hc, true_or, ↓reduceIte]
      iframe Hl
      ipureintro; exact fun _ => Hp
    · ihave %Hp := isLSN_prefix γ _ _ _ _ (Nat.le_of_not_lt hc) $$ Hl Hs
      simp only [BufferState.modify, hc, h, or_self, ↓reduceIte]
      iframe Hs
      ipureintro; exact fun _ => Hp

/-! ## A new buffer manager -/

/-- The state of a new buffer manager with the buffers `bufs`. The blocks `blks` are on disk. -/
def BufferMgrState.initial (bufs : List Loc) (blocks : GMap BlockId BlockHistory)
    (blks : List (BlockId × DiskBlock)) : BufferMgrState :=
  ⟨bufs.map .empty, blocks, blks.map fun m => (m.1, [.initial m.2])⟩

theorem mem_initial {blks : List (BlockId × DiskBlock)} {blk : BlockId} {h : BlockHistory} :
    (blk, h) ∈ blks.map (fun m => (m.1, [BlockVersion.initial m.2])) ↔
      ∃ b, (blk, b) ∈ blks ∧ h = [.initial b] := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨blk', b⟩, hm, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨b, hm, rfl⟩
  · rintro ⟨b, hm, rfl⟩
    exact ⟨_, hm, rfl⟩

theorem OnDisk.initial {dir logfile : GoString} {d : DiskState}
    {blks : List (BlockId × DiskBlock)}
    (H : ∀ m ∈ blks, dataFile dir logfile (filePath dir m.1.Filename') ∧
      blockOnDisk dir d m.1 = some m.2 ∧ m.2.length = diskBlockSize) :
    OnDisk dir logfile d (blks.map fun m => (m.1, [.initial m.2])) := by
  intro blk h hm
  obtain ⟨b, hb, rfl⟩ := mem_initial.mp hm
  obtain ⟨hD, hd, -⟩ := H _ hb
  refine ⟨hD, [], .initial b, hm, hd, fun h' hm' => ?_⟩
  obtain ⟨b', hb', rfl⟩ := mem_initial.mp hm'
  obtain rfl : b = b' := Option.some.inj (hd.symm.trans (H _ hb').2.1)
  exact List.prefix_rfl

theorem BufferMgrState.Wf.initial (bufs : List Loc) {blocks : GMap BlockId BlockHistory}
    {blks : List (BlockId × DiskBlock)} (H : ∀ m ∈ blks, m.2.length = diskBlockSize)
    (hblocks : ∀ blk h, blocks !! blk = some h ↔ ∃ b, (blk, b) ∈ blks ∧ h = [.initial b]) :
    (BufferMgrState.initial bufs blocks blks).Wf := by
  have key : ∀ {i : Nat} {s : BufferState},
      (BufferMgrState.initial bufs blocks blks).bufs[i]? = some s → ∃ b, s = .empty b :=
    fun {i s} hi => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
      exact ⟨b, rfl⟩
  constructor
  case holds => intro i s blk hi hb; obtain ⟨b, rfl⟩ := key hi; exact absurd hb (by simp [BufferState.empty])
  case unassigned => intro i s hi _; obtain ⟨b, rfl⟩ := key hi; exact ⟨rfl, rfl⟩
  case unique => intro i j s t blk hi _ hb _; obtain ⟨b, rfl⟩ := key hi; exact absurd hb (by simp [BufferState.empty])
  case current => exact fun blk h hh => .inl (mem_initial.mpr ((hblocks _ _).mp hh))
  case flushed => exact fun blk h hf => ⟨h, (hblocks _ _).mpr (mem_initial.mp hf), List.prefix_rfl⟩
  case written => exact fun blk h hh => ⟨h, mem_initial.mpr ((hblocks _ _).mp hh)⟩
  case length =>
    intro blk h v hh hv
    obtain ⟨b, hb, rfl⟩ := (hblocks _ _).mp hh
    rw [List.mem_singleton.mp hv]; exact H _ hb
  case page_length => intro i s hi; obtain ⟨b, rfl⟩ := key hi; exact List.length_replicate
  case pins => intro i s hi; obtain ⟨b, rfl⟩ := key hi; exact Nat.two_pow_pos _
  case lsn => intro i s hi _; obtain ⟨b, rfl⟩ := key hi; rfl

theorem available_initial (bufs : List Loc) (blocks : GMap BlockId BlockHistory)
    (blks : List (BlockId × DiskBlock)) :
    (BufferMgrState.initial bufs blocks blks).available = bufs.length := by
  unfold BufferMgrState.available BufferMgrState.initial
  rw [List.countP_eq_length.mpr fun s hs => ?_, List.length_map]
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs
  rfl

/-- The blocks of a new buffer manager need no records in the log. -/
theorem noLogs_initial {γ : BufferNames} (blks : List (BlockId × DiskBlock)) :
    ⊢ isDurable (GF := GF) γ.log [] -∗
      [∗list] f ∈ blks.map fun m => ((m.1, [.initial m.2]) : FlushedBlock),
        [∗list] v ∈ f.2, isDurable γ.log v.log := by
  have key : iprop(□ isDurable (GF := GF) γ.log []) ⊢
      [∗list] f ∈ blks.map fun m => ((m.1, [.initial m.2]) : FlushedBlock),
        [∗list] v ∈ f.2, isDurable γ.log v.log := BigSepL.bigSepL_intro fun k f hk => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hk)
    iintro #H
    iapply BigSepL.bigSepL_singleton.2
    rw [show (BlockVersion.initial m.2).log = [] from rfl]
    iexact H
  iintro #H
  iapply key
  imodintro
  iexact H

/-- The blocks of a new buffer manager are on disk. -/
theorem isFlushed_initial {γ : BufferNames} (blks : List (BlockId × DiskBlock)) :
    ⊢ monoListLbOwn (GF := GF) γ.flushed
        (blks.map fun m => ((m.1, [.initial m.2]) : FlushedBlock)) -∗
      [∗list] m ∈ blks, isFlushed γ m.1 [.initial m.2] := by
  have key : iprop(□ monoListLbOwn (GF := GF) γ.flushed
        (blks.map fun m => ((m.1, [.initial m.2]) : FlushedBlock))) ⊢
      [∗list] m ∈ blks, isFlushed γ m.1 [.initial m.2] := BigSepL.bigSepL_intro fun k m hk => by
    iintro #H
    unfold isFlushed
    iexists k
    iapply monoListIdxOwn_get k _ _ $$ H
    rw [List.getElem?_map, hk]; rfl
  iintro #H
  iapply key
  imodintro
  iexact H

/-- The ghost state for the versions of the blocks `blks`. -/
theorem ownBlocks_alloc (blks : List (BlockId × DiskBlock)) (h : (blks.map (·.1)).Nodup) :
    ⊢ |==> ∃ (γb : GName) (blocks : GMap BlockId BlockHistory),
      (ghostMapAuth γb 1 blocks : IProp GF) ∗
      ⌜∀ blk h, blocks !! blk = some h ↔ ∃ b, (blk, b) ∈ blks ∧ h = [.initial b]⌝ ∗
      [∗list] m ∈ blks, ghostMapElem γb m.1 (.own 1) [BlockVersion.initial m.2] := by
  induction blks with
  | nil =>
    imod ghost_map_alloc (∅ : GMap BlockId BlockHistory) with ⟨%γb, H, -⟩
    imodintro
    iexists γb, ∅
    iframe H
    isplitr
    · ipureintro
      refine fun blk h => ⟨fun hh => absurd hh (by simp), fun ⟨_, hm, _⟩ => absurd hm List.not_mem_nil⟩
    · iapply BigSepL.bigSepL_nil.2
      itrivial
  | cons m l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    imod ih h.2 with ⟨%γb, %blocks, H, %Hb, Hl⟩
    have hnone : blocks.lookup m.1 = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro h' hh
      obtain ⟨b, hb, -⟩ := (Hb _ _).mp hh
      exact h.1 (List.mem_map_of_mem (f := (·.1)) hb)
    imod ghost_map_insert m.1 [BlockVersion.initial m.2] hnone $$ H with ⟨H, Hm⟩
    imodintro
    iexists γb, _
    iframe H
    isplitr
    · ipureintro
      intro blk h'
      rw [GMap.lookup_insert_eq_iff]
      split
      · rename_i e; subst e
        constructor
        · rintro ⟨⟩; exact ⟨m.2, List.mem_cons_self, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          rcases List.mem_cons.mp hb with e | hb
          · rw [← e]
          · exact absurd (List.mem_map_of_mem (f := (·.1)) hb) h.1
      · rename_i e
        rw [Hb]
        refine exists_congr fun b => and_congr_left fun _ => ?_
        rw [List.mem_cons]
        exact ⟨.inr, fun h => h.resolve_left fun e' => e (e' ▸ rfl)⟩
    · iapply BigSepL.bigSepL_cons.2
      iframe Hm Hl

/-- The ghost state for the sizes of the files `files`. -/
theorem ownSizes_alloc (size : GoString → Nat) (files : List GoString) (h : files.Nodup) :
    ⊢ |==> ∃ (γs : GName) (sizes : GMap GoString Nat),
      (ghostMapAuth γs 1 sizes : IProp GF) ∗
      ⌜∀ f n, sizes !! f = some n ↔ f ∈ files ∧ size f = n⌝ ∗
      [∗list] f ∈ files, ghostMapElem γs f (.own 1) (size f) := by
  induction files with
  | nil =>
    imod ghost_map_alloc (∅ : GMap GoString Nat) with ⟨%γs, H, -⟩
    imodintro
    iexists γs, ∅
    iframe H
    isplitr
    · ipureintro; exact fun f n => by simp
    · iapply BigSepL.bigSepL_nil.2
      itrivial
  | cons f l ih =>
    rw [List.nodup_cons] at h
    imod ih h.2 with ⟨%γs, %sizes, H, %Hs, Hl⟩
    have hnone : sizes.lookup f = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      exact fun n hn => h.1 ((Hs _ _).mp hn).1
    imod ghost_map_insert f (size f) hnone $$ H with ⟨H, Hf⟩
    imodintro
    iexists γs, _
    iframe H
    isplitr
    · ipureintro
      intro f' n
      rw [GMap.lookup_insert_eq_iff]
      split
      · rename_i e; subst e; simp
      · rename_i e; rw [Hs, List.mem_cons]
        exact and_congr_left fun _ => ⟨.inr, fun h => h.resolve_left fun e' => e e'.symm⟩
    · iapply BigSepL.bigSepL_cons.2
      iframe Hf Hl

/-- A new buffer gets its element of the map from the buffers to their blocks. -/
theorem ownPinned_insert {γ : BufferNames} {bufs : List Loc} {b : Loc} (h : b ∉ bufs) :
    ⊢ ownPinned (GF := GF) γ bufs ==∗
      ownPinned γ (bufs ++ [b]) ∗ ghostMapElem γ.pins b (.own 1) (none : Option BlockId) := by
  unfold ownPinned
  iintro ⟨%pinned, H, %Hdom⟩
  have hnone : pinned.lookup b = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    exact fun v hv => h (Hdom _ _ hv)
  imod ghost_map_insert b (none : Option BlockId) hnone $$ H with ⟨H, Hb⟩
  imodintro
  iframe Hb
  iexists _
  iframe H
  ipureintro
  intro b' v hb'
  rw [GMap.lookup_insert_eq_iff] at hb'
  rw [List.mem_append, List.mem_singleton]
  split at hb'
  · rename_i e; exact .inr e.symm
  · exact .inl (Hdom _ _ hb')

/-- Two buffers have different addresses. -/
theorem ownBufferMem_ne {γ : BufferNames} {dir logfile : GoString} {bufs : List Loc} {b : Loc} :
    ⊢ ownBufferMem (GF := GF) γ dir logfile (.empty b) -∗
      ([∗list] s ∈ bufs.map BufferState.empty, ownBuffer γ dir logfile s) -∗ ⌜b ∉ bufs⌝ := by
  iintro Hb Hs %hb
  icases BigSepL.bigSepL_mem_acc (List.mem_map_of_mem hb) $$ Hs with ⟨Hb', -⟩
  unfold ownBuffer ownBufferMem
  iNamedSuffix Hb' "'"
  icases Hb with ⟨%p, %blk, Hb⟩
  iNamed Hb
  icases Hmem' with ⟨%p', %blk', Hb'⟩
  iNamedSuffix Hb' "'"
  iapply typedPointsto_own_false (V := w64) (n := 8) (by decide)
  iframe Hpins Hpins'

end defs

end github_com.iasakura.verified_simple_db.simpledb.buffer

end Perennial
