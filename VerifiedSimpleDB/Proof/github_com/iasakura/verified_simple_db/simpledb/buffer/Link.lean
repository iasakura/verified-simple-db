/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/buffer`: every
`<F>.wp_proof` of `VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/buffer/`
applied to its callees' results, in dependency order.

Written by hand, like the `Link` of `simpledb/file` (see there).
-/
module

public import Perennial.Proof.internal.sync.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Append
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Available
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__FlushAll
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Pin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Unpin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__chooseUnpinnedBuffer
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__findExistingBuffer
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__tryToPin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__GetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__GetRange
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__GetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__SetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__SetRange
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__SetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__assignToBlock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__flush
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__setModified
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.wp_newBuffer : github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_setModified : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.setModified.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.setModified.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_flush : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.flush.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Flush
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Write

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetInt.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetInt

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_GetString : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetString.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetString

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetInt.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_setModified

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_SetString : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetString.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetString
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_setModified

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_GetRange : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetRange.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetRange.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetRange

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_SetRange : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetRange.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.SetRange.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetRange
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_setModified

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_assignToBlock : github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.assignToBlock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.assignToBlock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_flush
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Read

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_findExistingBuffer : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.findExistingBuffer.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.findExistingBuffer.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_chooseUnpinnedBuffer : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.chooseUnpinnedBuffer.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.chooseUnpinnedBuffer.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_tryToPin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.tryToPin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.tryToPin.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_findExistingBuffer
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_chooseUnpinnedBuffer
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_assignToBlock

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.wp_NewBufferMgr : github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.wp_newBuffer
    sync.wp_NewCond

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Available : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Available.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Available.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Append : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Append.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Append.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Append

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_FlushAll : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.FlushAll.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_flush

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Unpin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Unpin.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    sync.Cond.wp_Broadcast

end link

/-! `Pin` uses the package `time`, whose specs need the clock and `HasLC.hasLC`. -/

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Pin : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Pin.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    sync.Cond.wp_Broadcast
    sync.Cond.wp_Wait
    time.wp_Now
    time.wp_Since
    time.wp_AfterFunc
    time.Timer.wp_Stop
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_tryToPin

end link

end Perennial
