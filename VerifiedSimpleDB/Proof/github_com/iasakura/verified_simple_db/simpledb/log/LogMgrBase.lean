/-
The ownership of the log.

What the clients of a `LogMgr` see (`γ : LogNames` names the ghost state of one `LogMgr`):

* `isLogMgr lm γ dir logfile`: `lm` is the log manager of the file `logfile` of the
  directory `dir`. Persistent.
* `ownLog γ recs`: the log holds exactly the records `recs`, on disk or not. `Append` adds
  a record to it.
* `isLSN γ lsn rs`: `lsn` is the LSN of the last record of `rs`, and the log starts with
  the records `rs`. Persistent.
* `isDurable γ rs`: the log on disk starts with the records `rs`. Persistent.
* `isLogIterator it rs`: the iterator `it` has yet to return the records `rs`, the last one
  first.

Who owns what. `NewLogMgr` takes the `1/2` of the log file that `FileMgr` leaves to its
callers.

* The invariant `logDiskInv` holds the `1/2` of the log file, at every step of the program.
  It says which records are on disk.
* The invariant of the mutex `mu` (`ownLogMgr`) holds the memory of the log manager, and one
  half of `γ.full` and of `γ.recs`. The thread that holds `mu` knows from these halves that no
  other thread changes the two lists, and from the lists which records the blocks in
  `logDiskInv` hold.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.Base
public import Perennial.Ghost.MonoList
public import Perennial.Ghost.DGhostVar

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.log

open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

/-- The ghost names of a log manager. -/
structure LogNames where
  /-- The records of the log, on disk or not. -/
  recs : GName
  /-- The records on disk. -/
  durable : GName
  /-- The records of the blocks before the last one, one list for each block. -/
  full : GName
  /-- The number of records in the log when the log manager was created, which does not
  change. -/
  start : GName

/-- What the mutex of a log manager protects. -/
structure LogState where
  /-- The records of the blocks of the log file but the last one, one list for each block. -/
  full : List BlockRecords
  /-- The contents of `logpage`: the last block as it will be. -/
  pg : DiskBlock
  /-- The records in `logpage`. -/
  cur : BlockRecords
  /-- The field `latestLSN`. -/
  latest : w64

/-- The records of the log. -/
def LogState.recs (s : LogState) : List Record := s.full.flatten ++ s.cur

structure LogState.Wf (s : LogState) : Prop where
  page : LogPage s.pg s.cur
  /-- `count` and `size` bound the number of records, so that LSNs do not overflow. -/
  count : s.full.flatten.length ≤ 511 * s.full.length
  size : s.full.length < 2 ^ 51

def logN : Namespace := nroot .@ "simpledb.log"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

/-- The log holds exactly the records `recs`. -/
def ownLog (γ : LogNames) (recs : List Record) : IProp GF :=
  monoListAuthOwn γ.recs (Qp.half 1) recs

/-- The log on disk starts with the records `rs`. -/
def isDurable (γ : LogNames) (rs : List Record) : IProp GF :=
  monoListLbOwn γ.durable rs

/-- The log starts with the records `rs`, and `lsn` is the LSN of the last one. A log manager
counts its LSNs from 1, after the `start` records that it found in the log. -/
def isLSN (γ : LogNames) (lsn : w64) (rs : List Record) : IProp GF :=
  iprop(∃ start : Nat, dghostVar γ.start .discard start ∗ monoListLbOwn γ.recs rs ∗
    ⌜rs.length = start + uint.nat lsn⌝)

instance (γ : LogNames) (recs : List Record) : Timeless (ownLog (GF := GF) γ recs) := by
  unfold ownLog; infer_instance
instance (γ : LogNames) (rs : List Record) : Persistent (isDurable (GF := GF) γ rs) := by
  unfold isDurable; infer_instance
instance (γ : LogNames) (rs : List Record) : Timeless (isDurable (GF := GF) γ rs) := by
  unfold isDurable; infer_instance
instance (γ : LogNames) (lsn : w64) (rs : List Record) :
    Persistent (isLSN (GF := GF) γ lsn rs) := by unfold isLSN; infer_instance

/-- What is on disk, at every step: the log file `f` holds some records, which the log
starts with. -/
def logDiskInv (γ : LogNames) (f : GoString) : IProp GF :=
  iprop(∃ (fb : List DiskBlock) (cb : DiskBlock) (full : List BlockRecords) (cur : BlockRecords),
    "Hfile" ∷ f d↦{½} (fb ++ [cb]) ∗
    "%Hblocks" ∷ ⌜FullBlocks fb full ∧ LogPage cb cur⌝ ∗
    "#Hrecs" ∷ monoListLbOwn γ.recs (full.flatten ++ cur) ∗
    "Hdurable" ∷ monoListAuthOwn γ.durable 1 (full.flatten ++ cur) ∗
    "Hfull" ∷ monoListAuthOwn γ.full (Qp.half 1) full)

instance (γ : LogNames) (f : GoString) : Timeless (logDiskInv (GF := GF) γ f) := by
  unfold logDiskInv; infer_instance

/-- What the mutex protects, in the state `s`: the fields `currentblk`, `latestLSN` and
`lastSavedLSN`, and the page `lp`. -/
def ownLogMgr (lm : Loc) (γ : LogNames) (logfile : GoString) (lp : Loc) (s : LogState) :
    IProp GF :=
  iprop(∃ (saved : w64) (srs : List Record),
    "Hcurrentblk" ∷ lm.[LogMgr, go!"currentblk"] ↦
      ({ Filename' := logfile, Number' := W64 s.full.length } : BlockId) ∗
    "Hlatest" ∷ lm.[LogMgr, go!"latestLSN"] ↦ s.latest ∗
    "Hsaved" ∷ lm.[LogMgr, go!"lastSavedLSN"] ↦ saved ∗
    "Hpage" ∷ ownPage lp s.pg ∗
    "Hfull" ∷ monoListAuthOwn γ.full (Qp.half 1) s.full ∗
    "Hrecs" ∷ monoListAuthOwn γ.recs (Qp.half 1) s.recs ∗
    "#Hlatest_lsn" ∷ isLSN γ s.latest s.recs ∗
    "#Hsaved_lsn" ∷ isLSN γ saved srs ∗
    "#Hsrs" ∷ isDurable γ srs ∗
    "%Hsrs" ∷ ⌜srs <+: s.recs⌝)

/-- The fields of a log manager that do not change, and the invariant `logDiskInv`. -/
def isLogMgrFields (lm : Loc) (γ : LogNames) (dir logfile : GoString) (fm lp : Loc) :
    IProp GF :=
  iprop("#Hfm" ∷ lm.[LogMgr, go!"fm"] ↦□ fm ∗
    "#Hlogfile" ∷ lm.[LogMgr, go!"logfile"] ↦□ logfile ∗
    "#Hlogpage" ∷ lm.[LogMgr, go!"logpage"] ↦□ lp ∗
    "#HisFm" ∷ isFileMgr fm dir ∗
    "#Hinv" ∷ inv logN (logDiskInv γ (filePath dir logfile)))

/-- `lm` is the log manager of the file `logfile` of the directory `dir`. -/
def isLogMgr (lm : Loc) (γ : LogNames) (dir logfile : GoString) : IProp GF :=
  iprop(∃ (γm : internal.sync.LockNames) (mu fm lp : Loc),
    "#Hmu" ∷ lm.[LogMgr, go!"mu"] ↦□ mu ∗
    "#Hfields" ∷ isLogMgrFields lm γ dir logfile fm lp ∗
    "#Hlock" ∷ sync.isMutex γm mu
      iprop(∃ s : LogState, ⌜s.Wf⌝ ∗ ownLogMgr lm γ logfile lp s))

instance (lm : Loc) (γ : LogNames) (dir logfile : GoString) (fm lp : Loc) :
    Persistent (isLogMgrFields (GF := GF) lm γ dir logfile fm lp) := by
  unfold isLogMgrFields; infer_instance
instance (lm : Loc) (γ : LogNames) (dir logfile : GoString) :
    Persistent (isLogMgr (GF := GF) lm γ dir logfile) := by
  unfold isLogMgr; infer_instance

/-- The fields of a log iterator, positioned at the offset `pos` of the block `blk`, whose
contents are `pg`. -/
def ownLogIterator (it fm : Loc) (blk : BlockId) (pg : DiskBlock) (pos : w64) : IProp GF :=
  iprop(∃ p : Loc,
    "Hfm" ∷ it.[LogIterator, go!"fm"] ↦ fm ∗
    "Hblk" ∷ it.[LogIterator, go!"blk"] ↦ blk ∗
    "Hp" ∷ it.[LogIterator, go!"p"] ↦ p ∗
    "Hpos" ∷ it.[LogIterator, go!"currentpos"] ↦ pos ∗
    "Hpage" ∷ ownPage p pg)

/-- The iterator `it` has yet to return the records `rs`, the last one first: the records
`cur` of its block, then those of the blocks before, `full`, which do not change. -/
def isLogIterator (it : Loc) (rs : List Record) : IProp GF :=
  iprop(∃ (γ : LogNames) (dir logfile : GoString) (fm : Loc) (n pos : w64) (pg : DiskBlock)
      (full : List BlockRecords) (cur : BlockRecords),
    "Hit" ∷ ownLogIterator it fm { Filename' := logfile, Number' := n } pg pos ∗
    "#HisFm" ∷ isFileMgr fm dir ∗
    "#Hinv" ∷ inv logN (logDiskInv γ (filePath dir logfile)) ∗
    "#Hfull" ∷ monoListLbOwn γ.full full ∗
    "%Hrs" ∷ ⌜rs = full.flatten ++ cur ∧ full.length = uint.nat n ∧ ∀ l ∈ full, l ≠ []⌝ ∗
    "%Hpg" ∷ ⌜pg.length = diskBlockSize ∧ uint.nat pos ≤ diskBlockSize ∧
      pg.drop (uint.nat pos) = encodeRecords cur⌝)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

theorem isLogMgrFields_open (lm : Loc) (γ : LogNames) (dir logfile : GoString) (fm lp : Loc) :
    isLogMgrFields (GF := GF) lm γ dir logfile fm lp ⊢
      lm.[LogMgr, go!"fm"] ↦□ fm ∗ lm.[LogMgr, go!"logfile"] ↦□ logfile ∗
      lm.[LogMgr, go!"logpage"] ↦□ lp ∗ isFileMgr fm dir ∗
      inv logN (logDiskInv γ (filePath dir logfile)) := .rfl

/-- The page in the ownership of the mutex. -/
theorem ownLogMgr_page (lm : Loc) (γ : LogNames) (logfile : GoString) (lp : Loc)
    (s : LogState) :
    ownLogMgr (GF := GF) lm γ logfile lp s ⊢
      ownPage lp s.pg ∗ (ownPage lp s.pg -∗ ownLogMgr lm γ logfile lp s) := by
  unfold ownLogMgr
  iintro H
  iNamed H
  iframe Hpage
  iintro Hpage
  iexists saved, srs
  iframe Hcurrentblk Hlatest Hsaved Hpage Hfull Hrecs Hlatest_lsn Hsaved_lsn Hsrs
  ipureintro; exact Hsrs

theorem isLSN_records (γ : LogNames) (lsn : w64) (rs : List Record) :
    isLSN (GF := GF) γ lsn rs ⊢ monoListLbOwn γ.recs rs := by
  unfold isLSN
  iintro ⟨%start, -, H, -⟩
  iexact H

theorem isLSN_le (γ : LogNames) (lsn : w64) (rs : List Record) :
    isLSN (GF := GF) γ lsn rs ⊢ ⌜uint.nat lsn ≤ rs.length⌝ := by
  unfold isLSN
  iintro ⟨%start, -, -, %h⟩
  ipureintro; omega

/-- LSNs are in the order of the records. -/
theorem isLSN_mono (γ : LogNames) (lsn1 lsn2 : w64) (rs1 rs2 : List Record)
    (h : uint.nat lsn1 ≤ uint.nat lsn2) :
    ⊢ isLSN (GF := GF) γ lsn1 rs1 -∗ isLSN γ lsn2 rs2 -∗ ⌜rs1.length ≤ rs2.length⌝ := by
  unfold isLSN
  iintro ⟨%start1, H1, -, %h1⟩ ⟨%start2, H2, -, %h2⟩
  ihave %Heq := dghostVar_agree $$ H1 H2
  ipureintro; omega

/-- The LSN of the next record. -/
theorem isLSN_append (γ : LogNames) (lsn : w64) (rs : List Record) (r : Record)
    (h : uint.nat (lsn + W64 1) = uint.nat lsn + 1) :
    ⊢ isLSN (GF := GF) γ lsn rs -∗ monoListLbOwn γ.recs (rs ++ [r]) -∗
      isLSN γ (lsn + W64 1) (rs ++ [r]) := by
  unfold isLSN
  iintro ⟨%start, Hstart, -, %h1⟩ Hlb
  iexists start
  iframe Hstart Hlb
  ipureintro
  rw [List.length_append, h]
  simp only [List.length_cons, List.length_nil]; omega

end lemmas

/-- The number of records fits in an LSN: a block holds at most 511 records. -/
theorem LogState.Wf.recs_lt {s : LogState} (h : s.Wf) : s.recs.length < 2 ^ 63 := by
  have h1 := h.count
  have h2 := h.page.count
  have h3 := h.size
  rw [LogState.recs, List.length_append]
  omega

/-- If the records on disk are all the records of the log, those of the last block are the
ones in `logpage`. -/
theorem LogState.cur_eq {s : LogState} {cur : BlockRecords}
    (h1 : s.full.flatten ++ cur <+: s.recs) (h2 : s.recs <+: s.full.flatten ++ cur) :
    cur = s.cur :=
  List.append_cancel_left (h1.eq_of_length_le h2.length_le)

section ghost
variable {GF : BundledGFunctors} [AllG GF] {A : Type} [Pos.Countable A]

theorem monoList_halves (γ : GName) (l : List A) :
    monoListAuthOwn (GF := GF) γ 1 l ⊣⊢
      monoListAuthOwn γ (Qp.half 1) l ∗ monoListAuthOwn γ (Qp.half 1) l := by
  conv => lhs; rw [← Qp.half_add_half 1]
  exact (monoListAuthOwn_fractional γ l).fractional _ _

/-- The two halves of a list, extended. -/
theorem monoList_update_halves (γ : GName) (l1 l2 l' : List A) (h : l1 <+: l') :
    ⊢ monoListAuthOwn (GF := GF) γ (Qp.half 1) l1 -∗ monoListAuthOwn γ (Qp.half 1) l2 ==∗
      monoListAuthOwn γ (Qp.half 1) l' ∗ monoListAuthOwn γ (Qp.half 1) l' := by
  iintro H1 H2
  ihave %Heq := monoListAuthOwn_agree γ _ _ l1 l2 $$ H1 H2
  obtain ⟨-, rfl⟩ := Heq
  ihave H := (monoList_halves γ l1).2 $$ [$H1 $H2]
  imod monoListAuthOwn_update l' h $$ H with ⟨H, -⟩
  imodintro
  iapply (monoList_halves γ l').1 $$ H

end ghost

end github_com.iasakura.verified_simple_db.simpledb.log

end Perennial
