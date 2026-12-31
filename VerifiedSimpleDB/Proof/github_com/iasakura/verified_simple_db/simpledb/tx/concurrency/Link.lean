/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency`: every
`<F>.wp_proof` of
`VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/tx/concurrency/` applied to
its callees' results, in dependency order.

Written by hand, like the `Link` of `simpledb/file` (see there).
-/
module

public import Perennial.Proof.internal.sync.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__Release
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__SLock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__XLock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__SLock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__Unlock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__XLock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__lock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable__tryLock
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.wp_NewLockTable : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable.wp_proof
    sync.wp_NewCond

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_tryLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.tryLock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.tryLock.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_Unlock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.Unlock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.Unlock.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    sync.Cond.wp_Broadcast

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.wp_NewConcurrencyMgr : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewConcurrencyMgr.wp_proof

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_Release : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.Release.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.Release.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_Unlock

end link

/-! `LockTable.lock` uses the package `time`, whose specs need the clock and `HasLC.hasLC`. So its
callers need them, too. -/

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_lock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.lock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.lock.wp_proof
    (sync.Mutex.Lock.wp_proof internal.sync.Mutex.wp_Lock)
    (sync.Mutex.Unlock.wp_proof internal.sync.Mutex.wp_Unlock)
    sync.Cond.wp_Broadcast
    sync.Cond.wp_Wait
    time.wp_Now
    time.wp_Since
    time.wp_AfterFunc
    time.Timer.wp_Stop
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_tryLock

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_SLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.SLock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.SLock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_lock

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_XLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.XLock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.XLock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_lock

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_SLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.SLock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_SLock

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_XLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.wp_SLock
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.LockTable.wp_XLock

end link

end Perennial
