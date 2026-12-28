/-
The ownership of the files a `FileMgr` manages.

The files of the database directory `dir` are the disk's files named `dir/name`
(`filePath dir name`), for every `name`. `NewFileMgr` takes the points-to of all of them
and divides each into two halves:

* the invariant of the mutex `mu` holds one half of every file (`fileMgrInv`);
* the caller gets the other half, `filePath dir name d↦{½} bs`.

A half is enough to know the blocks of a file, and both are needed to write it. So the
thread that holds `mu` knows that no other thread changes the files, which `Append` needs
between its `disk.Size` and its `disk.Write`; and a write takes the caller's half at one
step, the one at which the disk changes.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Base
public import VerifiedSimpleDB.Ext.Disk.Specs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.file

/-- The name, for the disk, of the file `name` of the directory `dir` (`FileMgr.path`). -/
def filePath (dir name : GoString) : GoString := dir ++ go!"/" ++ name

/-- The files of the directory `dir`. -/
def inDir (dir f : GoString) : Prop := ∃ name, f = filePath dir name

theorem inDir_filePath (dir name : GoString) : inDir dir (filePath dir name) := ⟨name, rfl⟩

/-- The contents of a block that `Append` adds. -/
def zeroBlock : DiskBlock := List.replicate diskBlockSize (W8 0)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

/-- One half of a file. -/
notation "½" => DFrac.own (Qp.half 1)

/-- What the mutex of a file manager protects: one half of every file of `dir`. -/
def fileMgrInv (dir : GoString) : IProp GF :=
  iprop(∃ d : DiskState, diskFiles gooseDiskGS (Qp.half 1) d (inDir dir))

/-- `fm` is a file manager of the directory `dir`. -/
def isFileMgr (fm : Loc) (dir : GoString) : IProp GF :=
  iprop(∃ (γ : internal.sync.LockNames) (mu : Loc),
    "#mu" ∷ fm.[FileMgr, go!"mu"] ↦□ mu ∗
    "#dir" ∷ fm.[FileMgr, go!"dir"] ↦□ dir ∗
    "#Hlock" ∷ sync.isMutex γ mu (fileMgrInv dir))

instance isFileMgr_persistent (fm : Loc) (dir : GoString) :
    Persistent (isFileMgr (GF := GF) fm dir) := by
  unfold isFileMgr; infer_instance

/-- The parts of `isFileMgr`. -/
theorem isFileMgr_open (fm : Loc) (dir : GoString) :
    isFileMgr (GF := GF) fm dir ⊢ ∃ (γ : internal.sync.LockNames) (mu : Loc),
      □ fm.[FileMgr, go!"mu"] ↦□ mu ∗ □ fm.[FileMgr, go!"dir"] ↦□ dir ∗
      □ sync.isMutex γ mu (fileMgrInv dir) := by
  unfold isFileMgr
  iintro H
  iNamed H
  iexists γ, mu
  iframe #

end defs

end github_com.iasakura.verified_simple_db.simpledb.file

end Perennial
