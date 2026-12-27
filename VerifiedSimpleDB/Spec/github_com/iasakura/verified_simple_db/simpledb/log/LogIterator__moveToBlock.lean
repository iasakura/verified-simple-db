/-
`github.com/iasakura/verified-simple-db/simpledb/log.LogIterator.moveToBlock`'s spec.
-/
module

public import Perennial.ProgramLogic.AtomicFupd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgrBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.log

/-- `it.moveToBlock(blk)`: the iterator is positioned at the newest record of the block
`blk`. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.spec : Prop :=
  ∀ (it fm : Loc) (dir : GoString) (blk0 blk : BlockId) (pg0 : List w8) (pos0 : w64),
      pg0.length = diskBlockSize →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isFileMgr fm dir ∗
        ownLogIterator it fm blk0 pg0 pos0 }}
    <<{ ∀∀ (q : DFrac) (bs : List (List w8)) (pg : List w8),
        filePath dir blk.Filename' d↦{q} bs ∗ ⌜bs[uint.nat blk.Number']? = some pg⌝ }>>
      (App (Val (it @!! go.GoType.PointerType LogIterator.ty @!! go!"moveToBlock")) (Val #blk)) @@ ∅
    <<{ filePath dir blk.Filename' d↦{q} bs }>>
    {{ RET #(); ownLogIterator it fm blk pg (boundaryOf pg (W64 diskBlockSize)) ∗
        ⌜pg.length = diskBlockSize⌝ }}

end spec

end Perennial
