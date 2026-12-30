/-
`github.com/iasakura/verified-simple-db/simpledb/log.boundary`'s spec.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.simpledb.log

/-- `boundary(p, blocksize)`: the offset of the newest record of the block in the page `p`, and
`blocksize` if it has none. -/
abbrev github_com.iasakura.verified_simple_db.simpledb.log.boundary.spec : Prop :=
  ∀ (p : Loc) (pg : DiskBlock) (blocksize : w64), 8 ≤ pg.length →
    {{ isPkgInit (PROP := IProp GF) pkg ∗ ownPage p pg }}
      (App (App (Val (@! boundary)) (Val #p)) (Val #blocksize))
    {{ RET #(boundaryOf pg blocksize); ownPage p pg }}

end spec

end Perennial
