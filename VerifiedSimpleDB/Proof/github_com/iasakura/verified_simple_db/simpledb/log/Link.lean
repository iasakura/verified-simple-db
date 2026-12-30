/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/log`: every
`<F>.wp_proof` of `VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/log/`
applied to its callees' results, in dependency order.

Written by hand, like the `Link` of `simpledb/file` (see there).
-/
module

public import Perennial.Proof.internal.sync.Link
public import Perennial.Proof.sync.Mutex__Lock
public import Perennial.Proof.sync.Mutex__Unlock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__HasNext
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__Next
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__moveToBlock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Append
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Flush
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Iterator
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__appendNewBlock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__flush_
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.boundary
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.log.wp_boundary : github_com.iasakura.verified_simple_db.simpledb.log.boundary.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.boundary.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetInt

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_moveToBlock : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Read
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.log.wp_boundary

theorem github_com.iasakura.verified_simple_db.simpledb.log.wp_newLogIterator : github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.newLogIterator.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_moveToBlock

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_HasNext : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_Next : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.Next.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.Next.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewBlockId
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetBytes
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_moveToBlock

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Write

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_appendNewBlock : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.appendNewBlock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.appendNewBlock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Append
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt

theorem github_com.iasakura.verified_simple_db.simpledb.log.wp_NewLogMgr : github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Length
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Append
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewBlockId
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Read

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Append : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Append.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.log.wp_boundary
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_flush
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_appendNewBlock
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetBytes
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_flush

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Iterator : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Iterator.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_flush
    github_com.iasakura.verified_simple_db.simpledb.log.wp_newLogIterator

end link

end Perennial
