/-
`github.com/iasakura/verified-simple-db/simpledb/buffer.NewBufferMgr`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (LogNames Record isLogMgr isLSN)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.buffer

/-- `NewBufferMgr(fm, lm, numbuffs)`: a buffer manager of the files of `dir` but the log file. It takes
the part of these files that `fm` leaves to its callers. `d` are the files. The caller says which
of their blocks it will use: `blks`, with what the disk holds of them, and the sizes of which files:
`files`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr.spec : Prop :=
  ∀ (fm lm : Loc) (γl : LogNames) (dir logfile : GoString) (numbuffs : w64) (d : DiskState)
    (blks : List (BlockId × DiskBlock)), (blks.map (·.1)).Nodup →
    (∀ m ∈ blks, dataFile dir logfile (file.filePath dir m.1.Filename') ∧
      blockOnDisk dir d m.1 = some m.2 ∧ m.2.length = diskBlockSize) →
    ∀ files : List GoString, files.Nodup →
    (∀ f ∈ files, dataFile dir logfile (file.filePath dir f)) →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗ isLogMgr lm γl dir logfile ∗
        diskFiles gooseDiskGS (Qp.half 1) d (dataFile dir logfile) }}
      (App (App (App (Val (@! NewBufferMgr)) (Val #fm)) (Val #lm)) (Val #numbuffs))
    {{ (bm : Loc) (γ : BufferNames), RET #bm; isBufferMgr bm γ dir logfile ∗ ⌜γ.log = γl⌝ ∗
        ([∗list] m ∈ blks, ownBlock γ m.1 1 [.initial m.2] ∗ isFlushed γ m.1 [.initial m.2]) ∗
        [∗list] f ∈ files, ownSize γ f 1 (d (file.filePath dir f)).length }}

end spec

end Perennial
