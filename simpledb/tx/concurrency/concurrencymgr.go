package concurrency

import "github.com/iasakura/verified-simple-db/simpledb/file"

// A ConcurrencyMgr has the locks of one transaction. Only the thread of the
// transaction uses it.
type ConcurrencyMgr struct {
	// locktbl is the lock table of all transactions. (In the book, it is a
	// static variable of the class.)
	locktbl *LockTable
	// locks has the blocks that the transaction has locked: true stands for an
	// xlock, false for an slock.
	locks map[file.BlockId]bool
}

// NewConcurrencyMgr returns the concurrency manager of a transaction that has
// no locks. The transactions that use the same blocks must use the same lock
// table.
func NewConcurrencyMgr(locktbl *LockTable) *ConcurrencyMgr {
	return &ConcurrencyMgr{locktbl: locktbl, locks: make(map[file.BlockId]bool)}
}

// SLock gets an slock on blk, unless the transaction already has a lock on it.
// It returns false if the lock table could not give it the lock in time.
func (cm *ConcurrencyMgr) SLock(blk file.BlockId) bool {
	_, locked := cm.locks[blk]
	if locked {
		return true
	}
	if !cm.locktbl.SLock(blk) {
		return false
	}
	cm.locks[blk] = false
	return true
}

// XLock gets the xlock on blk, unless the transaction already has it. It first
// gets an slock, which the XLock of the lock table needs. If it returns false,
// the transaction may have this slock.
func (cm *ConcurrencyMgr) XLock(blk file.BlockId) bool {
	if cm.locks[blk] {
		return true
	}
	if !cm.SLock(blk) {
		return false
	}
	if !cm.locktbl.XLock(blk) {
		return false
	}
	cm.locks[blk] = true
	return true
}

// Release releases all locks of the transaction, at its end.
func (cm *ConcurrencyMgr) Release() {
	for blk := range cm.locks {
		cm.locktbl.Unlock(blk)
	}
	clear(cm.locks)
}
