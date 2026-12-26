/-
Shared definitions of the proofs of `github.com/iasakura/verified-simple-db/simpledb/disk`:
the package's `isPkgInit`.
-/
module

public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.simpledb.disk
public import VerifiedSimpleDB.Ext.Disk.Specs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.iasakura.verified_simple_db.simpledb.disk

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.disk.Assumptions]

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.disk :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.github_com.iasakura.verified_simple_db.simpledb.disk :=
  build_get_is_pkg_init_wf

end wps

end github_com.iasakura.verified_simple_db.simpledb.disk

end Perennial
