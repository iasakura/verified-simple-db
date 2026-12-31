// Package concurrency is SimpleDB's concurrency manager (Sciore, ch. 5,
// simpledb.tx.concurrency): LockTable and ConcurrencyMgr (strict two-phase
// locking with slocks and xlocks).
package concurrency

import (
	"sync"
	"time"

	"github.com/iasakura/verified-simple-db/simpledb/file"
)

// maxWait is how long SLock and XLock wait for a lock (the book's MAX_TIME).
const maxWait time.Duration = 10 * time.Second

// maxSLocks is the most slocks a block can have.
const maxSLocks int64 = 1<<63 - 1

// A LockTable has the locks of all transactions on blocks. Any number of
// transactions can have an slock (shared lock) on a block at the same time. A
// transaction that has the xlock (exclusive lock) on a block is the only one
// that has a lock on it.
type LockTable struct {
	// mu protects locks.
	mu *sync.Mutex
	// unlocked is signalled when a lock is released, and when an SLock or XLock
	// has waited for too long.
	unlocked *sync.Cond
	// locks has the locked blocks: -1 stands for an xlock, and a positive number
	// is the number of slocks.
	locks   map[file.BlockId]int64
	maxWait time.Duration // maxWait, except in tests
}

// NewLockTable returns a lock table without locks.
func NewLockTable() *LockTable {
	mu := new(sync.Mutex)
	return &LockTable{
		mu:       mu,
		unlocked: sync.NewCond(mu),
		locks:    make(map[file.BlockId]int64),
		maxWait:  maxWait,
	}
}

// SLock gets an slock on blk, and returns true. While another transaction has
// the xlock, it waits. If this takes too long, the transactions may be waiting
// for each other, and SLock returns false (where the book's sLock throws
// LockAbortException).
func (lt *LockTable) SLock(blk file.BlockId) bool {
	return lt.lock(blk, false)
}

// XLock turns the slock that the caller has on blk into the xlock, and returns
// true. While other transactions have slocks, it waits. If this takes too long,
// XLock returns false, and the caller still has its slock.
func (lt *LockTable) XLock(blk file.BlockId) bool {
	return lt.lock(blk, true)
}

// Unlock releases the slock or the xlock that the caller has on blk.
//
// The book's unlock wakes the waiting transactions only when blk has no lock
// any more. A transaction that has an slock and waits for the xlock would then
// sleep until its time is over, although the last of the other slocks is gone.
func (lt *LockTable) Unlock(blk file.BlockId) {
	lt.mu.Lock()
	val := lt.locks[blk]
	if val > 1 {
		lt.locks[blk] = val - 1
	} else {
		delete(lt.locks, blk)
	}
	lt.unlocked.Broadcast()
	lt.mu.Unlock()
}

// lock is XLock if xlock is true, and SLock otherwise.
//
// A wait of a sync.Cond has no time limit, unlike Java's. So a timer wakes the
// waiting threads when the time is over. The timer takes mu, so that it cannot
// fire between the test of the loop and the wait.
func (lt *LockTable) lock(blk file.BlockId, xlock bool) bool {
	lt.mu.Lock()
	ok := lt.tryLock(blk, xlock)
	if !ok {
		start := time.Now()
		timer := time.AfterFunc(lt.maxWait, func() {
			lt.mu.Lock()
			lt.unlocked.Broadcast()
			lt.mu.Unlock()
		})
		for !ok && time.Since(start) < lt.maxWait {
			lt.unlocked.Wait()
			ok = lt.tryLock(blk, xlock)
		}
		timer.Stop()
	}
	lt.mu.Unlock()
	return ok
}

// tryLock is lock without waiting: it returns false if a lock of another
// transaction is in the way. mu is held.
func (lt *LockTable) tryLock(blk file.BlockId, xlock bool) bool {
	val := lt.locks[blk] // 0 if blk is not locked
	if xlock {
		// The caller has one of the val slocks.
		if val > 1 {
			return false
		}
		lt.locks[blk] = -1
		return true
	}
	// The book does not check maxSLocks. One more slock would make val negative.
	// No program lives long enough to get here.
	if val < 0 || val == maxSLocks {
		return false
	}
	lt.locks[blk] = val + 1
	return true
}
