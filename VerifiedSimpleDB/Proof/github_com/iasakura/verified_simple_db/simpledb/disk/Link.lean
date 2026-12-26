/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/disk`: every
`<F>.wp_proof` of `VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/disk/`.
Written by hand, in the form of Perennial's `etc/gen-link.py`.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.disk.Read
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.disk.Size
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.disk.Write

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.disk.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.disk.wp_Read : github_com.iasakura.verified_simple_db.simpledb.disk.Read.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.disk.Read.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.disk.wp_Write : github_com.iasakura.verified_simple_db.simpledb.disk.Write.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.disk.Write.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.disk.wp_Size : github_com.iasakura.verified_simple_db.simpledb.disk.Size.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.disk.Size.wp_proof

end link

end Perennial
