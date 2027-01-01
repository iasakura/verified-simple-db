/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/tx`: every
`<F>.wp_proof` of
`VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/tx/` applied to
its callees' results, in dependency order.

Written by hand, like the `Link` of `simpledb/file` (see there).
-/
module

public import Perennial.Proof.internal.sync.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.github_com.goose_lang.std.std_core.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Append
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__AvailableBuffers
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__BlockSize
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Commit
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__GetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__GetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Pin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Rollback
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__SetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__SetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Size
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Unpin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr__NewTransaction
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr__nextTxnum
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__getBuffer
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__pin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__unpin
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.bufferList__unpinAll
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.wp_newBufferList : github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.newBufferList.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_getBuffer : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.getBuffer.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.getBuffer.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_unpin : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpin.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Unpin

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_unpinAll : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpinAll.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.unpinAll.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Unpin

theorem github_com.iasakura.verified_simple_db.simpledb.tx.wp_endOfFile : github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewBlockId

theorem github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.wp_nextTxnum : github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.nextTxnum.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.nextTxnum.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    github_com.goose_lang.std.std_core.wp_SumAssumeNoOverflow

theorem github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.wp_NewTransaction : github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.NewTransaction.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.NewTransaction.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.TransactionMgr.wp_nextTxnum
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_NewRecoveryMgr
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.wp_NewConcurrencyMgr
    github_com.iasakura.verified_simple_db.simpledb.tx.wp_newBufferList

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_Commit : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Commit.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Commit.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_Commit
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_Release
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_unpinAll

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_Unpin : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Unpin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Unpin.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_unpin

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.BlockSize.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.BlockSize.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_BlockSize

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_AvailableBuffers : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.AvailableBuffers.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.AvailableBuffers.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Available

end link

/-! `BufferMgr.Pin` and `LockTable.lock` use the package `time`, whose specs need the clock and
`HasLC.hasLC`. So their callers need them, too. -/

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_pin : github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.pin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.pin.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Pin

theorem github_com.iasakura.verified_simple_db.simpledb.tx.wp_NewTransactionMgr : github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_Recover
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.wp_NewLockTable

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_Rollback : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Rollback.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Rollback.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_Rollback
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_Release
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_unpinAll

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_Pin : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Pin.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Pin.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_pin

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_GetInt : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetInt.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_SLock
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_getBuffer
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_GetInt

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_GetString : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.GetString.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_SLock
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_getBuffer
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_GetString

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetInt.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_XLock
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_getBuffer
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_SetInt

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_SetString : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.SetString.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_XLock
    github_com.iasakura.verified_simple_db.simpledb.tx.bufferList.wp_getBuffer
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_SetString

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_Size : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Size.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Size.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.wp_endOfFile
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_SLock
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.wp_Length

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.wp_Append : github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Append.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Append.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.wp_endOfFile
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_XLock
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Append

end link

end Perennial
