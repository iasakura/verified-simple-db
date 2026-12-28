/-
The disk extension of GooseLang [Trusted definitions!]: the model of
`simpledb/disk` (Go), after Perennial's `GooseLang/Ext/Fs`.

A node's disk is a function from file names to files, a file being a list of
blocks of `diskBlockSize` (4096) bytes. A file that does not exist is the empty
list: the Go side creates a file, empty, when it is first used, and no operation
tells the two apart.

* `"Read"` of `(f, blk)` returns the contents of block `blk` of the file `f`. It
  has no step if `blk` is not a block of the file (Go returns zeros), so proofs
  must show that this does not happen.
* `"Write"` of `(f, blk, data)`, `data` having `diskBlockSize` bytes:
  * `blk` below the number of blocks `n` of the file: the block becomes `data`;
  * `blk = n`: the file gets one more block, `data`;
  * `blk > n`: no step (Go extends the file with zero blocks), unless:
  * `blk ≥ diskMaxBlocks`, whatever `n`: the operation does not return
    (`AngelicExit`, an infinite loop). No file has such a block, so Go's `offset`
    gives an offset that every attempt fails at, and Go retries forever.
* `"Size"` of `f` returns the number of blocks of the file.
* Each operation is one atomic step that cannot fail. A written block is
  durable, and a crash (`ExtSemantics.crash`) leaves the files unchanged.
* Initial states (`ExtSemantics.initLocal`): any files, of at most
  `diskMaxBlocks` blocks (true of every file, whose size is at most `2^63 - 1`
  bytes), each of `diskBlockSize` bytes.
* No operation changes the heap; names and contents are passed and returned as Go
  strings.

What is assumed about the real machine:
* A crash during the write of a block leaves the old block or the new one, not a
  mix of them. POSIX does not guarantee this: `O_SYNC` is about what holds after
  the write has returned.
* A crash during a write that adds a block leaves the file with or without it.
  A part of a block at the end of a file is no block: Go's `Size` rounds down.
* Two names are two files. This is false of two paths to one file (`x` and
  `./x`, links), which a program must not use together.
* Nothing else writes the files.
-/
module

public import Perennial.GooseLang.Lang

@[expose] public section

namespace Perennial

/-- The contents of a block: `diskBlockSize` bytes (`DiskWf`, not the type, says so). -/
abbrev DiskBlock := List w8

/-- A file: its blocks. -/
abbrev DiskFile := List DiskBlock

/-- The files of a node, by name. -/
abbrev DiskState := GoString → DiskFile

instance : Inhabited DiskState := ⟨fun _ => []⟩

/-- The size of a block in bytes (Go's `disk.BlockSize`). -/
def diskBlockSize : Nat := 4096

/-- The most blocks a file can have: `diskMaxBlocks * 4096 ≤ 2^63 - 1`. -/
def diskMaxBlocks : Nat := 2 ^ 51 - 1

/-- The disk extension. It has no values of its own and no global state. -/
@[reducible] def diskExt : GooseExt where
  name := "github.com/iasakura/verified-simple-db/simpledb/disk"
  Val := Empty
  LocalState := DiskState
  GlobalState := Unit

/-- The blocks `bs` with block `i` replaced by `b`, or with `b` added at the end if
`i = bs.length`. -/
def writeBlock (bs : DiskFile) (i : Nat) (b : DiskBlock) : DiskFile :=
  bs.take i ++ b :: bs.drop (i + 1)

open Classical in
/-- The files `d` with the file `f` replaced by `bs`. -/
noncomputable def setFile (d : DiskState) (f : GoString) (bs : DiskFile) : DiskState :=
  fun f' => if f = f' then bs else d f'

/-- Every file has at most `diskMaxBlocks` blocks, each of `diskBlockSize` bytes. -/
def DiskWf (d : DiskState) : Prop :=
  ∀ f, (d f).length ≤ diskMaxBlocks ∧ ∀ b ∈ d f, b.length = diskBlockSize

section disk
variable [GooseExts] [GoGlobalContext]

/-- The step relation of the disk. -/
def DiskStep (op : String) (v : val) (h : GMap Loc (NonAtomic val)) (d : DiskState) (_g : Unit)
    (e' : Expr) (h' : GMap Loc (NonAtomic val)) (d' : DiskState) (_g' : Unit) : Prop :=
  h' = h ∧
  match op with
  | "Read" => ∃ (f : GoString) (blk : w64) (b : DiskBlock),
      v = PairV (#f) (#blk) ∧ (d f)[uint.nat blk]? = some b ∧ e' = Val (#b) ∧ d' = d
  | "Write" => ∃ (f : GoString) (blk : w64) (data : DiskBlock),
      v = PairV (PairV (#f) (#blk)) (#data) ∧ data.length = diskBlockSize ∧
      ((uint.nat blk < diskMaxBlocks ∧ uint.nat blk ≤ (d f).length ∧
          e' = Val (#()) ∧ d' = setFile d f (writeBlock (d f) (uint.nat blk) data)) ∨
        (diskMaxBlocks ≤ uint.nat blk ∧
          e' = App (Val (GoInstruction AngelicExit)) (Val (#())) ∧ d' = d))
  | "Size" => ∃ (f : GoString),
      v = #f ∧ e' = Val (#(W64 (d f).length)) ∧ d' = d
  | _ => False

end disk

/-- On a crash, the files survive unchanged. -/
instance disk_semantics : ExtSemantics diskExt where
  step := fun _ => DiskStep
  crash d d' := d' = d
  initLocal d _ := DiskWf d

/-- The initial states are satisfiable (`ExtSemantics.initLocal`): no files. -/
example : ∃ g s, disk_semantics.initGlobal g ∧ disk_semantics.initLocal s g :=
  ⟨(), fun _ => [], trivial, fun _ => ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩

end Perennial
