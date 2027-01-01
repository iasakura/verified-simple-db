/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/file`: every
`<F>.wp_proof` of `VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/file/`
applied to its callees' results, in dependency order.

Written by hand, in the form of Perennial's `etc/gen-link.py` (which reads the specs of
`Perennial/Spec` only, so it cannot link a package of this repository). It takes the
proofs of `encoding/binary` it needs one by one: that package's own `Link` also imports the
proofs of `math` and `strconv`, which take long to build. Likewise the two methods of
`sync.Mutex`, for `sync`.
-/
module

public import Perennial.Proof.encoding.binary.bigEndian__PutUint64
public import Perennial.Proof.encoding.binary.bigEndian__Uint64
public import Perennial.Proof.internal.sync.Link
public import Perennial.Proof.sync.Mutex__Lock
public import Perennial.Proof.sync.Mutex__Unlock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.disk.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Append
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Length
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Read
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Write
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__path
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.MaxLength
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.NewPage
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.NewPageFromBytes
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetRange
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetBytes
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetRange
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetBytes
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__SetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Page__contents

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.file.wp_MaxLength : github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.MaxLength.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.NewPage.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPageFromBytes : github_com.iasakura.verified_simple_db.simpledb.file.NewPageFromBytes.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.NewPageFromBytes.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_contents : github_com.iasakura.verified_simple_db.simpledb.file.Page.contents.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.contents.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.GetInt.wp_proof encoding.binary.bigEndian.Uint64.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.SetInt.wp_proof encoding.binary.bigEndian.PutUint64.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.wp_proof github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetInt

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.SetBytes.wp_proof github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetString : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.wp_proof github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetBytes

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetRange : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.GetRange.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetRange : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetRange.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.SetRange.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetString : github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.Page.SetString.wp_proof github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetBytes

section filemgr
variable [HasExt diskExt]

theorem github_com.iasakura.verified_simple_db.simpledb.file.wp_NewBlockId : github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.wp_NewFileMgr : github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.NewFileMgr.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_path : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Length : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.wp_proof github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_path github_com.iasakura.verified_simple_db.simpledb.disk.wp_Size

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Read : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_path github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_contents github_com.iasakura.verified_simple_db.simpledb.disk.wp_Read

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Write : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_path github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_contents github_com.iasakura.verified_simple_db.simpledb.disk.wp_Write

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Append : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_path github_com.iasakura.verified_simple_db.simpledb.disk.wp_Size github_com.iasakura.verified_simple_db.simpledb.disk.wp_Write

end filemgr

end link

end Perennial
