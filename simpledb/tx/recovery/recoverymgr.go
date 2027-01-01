// Package recovery is SimpleDB's recovery manager (Sciore, ch. 5,
// simpledb.tx.recovery): RecoveryMgr, Recover and the log records; undo-only
// recovery.
package recovery

import (
	"github.com/iasakura/verified-simple-db/simpledb/buffer"
	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// A RecoveryMgr changes blocks for one transaction, and keeps in the log what it
// takes to undo the changes. Only the thread of the transaction uses it.
//
// The book's RecoveryMgr has a reference to its Transaction, which pins the
// blocks and changes them in an undo. Here it uses the buffer manager, so that
// package tx can import this package.
type RecoveryMgr struct {
	lm    *log.LogMgr
	bm    *buffer.BufferMgr
	txnum uint64
}

// NewRecoveryMgr returns the recovery manager of the new transaction txnum, which
// is not 0. No other transaction has had this number since Recover.
func NewRecoveryMgr(txnum uint64, lm *log.LogMgr, bm *buffer.BufferMgr) *RecoveryMgr {
	appendTxRecord(lm, opStart, txnum)
	return &RecoveryMgr{lm: lm, bm: bm, txnum: txnum}
}

// SetInt writes the integer n at offset of the block blk, in its buffer b, which
// must be pinned. Until the end of the transaction, no other transaction may
// change blk.
//
// The book's setInt only appends the log record and returns its LSN. Its
// Transaction then changes the page, and gives the LSN to the buffer.
func (rm *RecoveryMgr) SetInt(b *buffer.Buffer, blk file.BlockId, offset uint64, n uint64) {
	lsn := rm.logUpdate(b, blk, offset, file.IntSize)
	b.SetInt(offset, n, rm.txnum, lsn)
}

// SetString is SetInt for the string s.
func (rm *RecoveryMgr) SetString(b *buffer.Buffer, blk file.BlockId, offset uint64, s string) {
	lsn := rm.logUpdate(b, blk, offset, file.MaxLength(uint64(len(s))))
	b.SetString(offset, s, rm.txnum, lsn)
}

// logUpdate appends the record of a change of the length bytes at offset of blk
// to the log, and returns its LSN. The change comes after it.
func (rm *RecoveryMgr) logUpdate(b *buffer.Buffer, blk file.BlockId, offset uint64, length uint64) uint64 {
	old := b.GetRange(offset, length)
	return appendUpdate(rm.lm, rm.txnum, blk, offset, old)
}

// Commit ends the transaction. When it returns, a crash does not undo the changes
// of the transaction any more.
//
// The changes are on disk before the commit record is, so Recover has no changes
// to redo.
func (rm *RecoveryMgr) Commit() {
	rm.bm.FlushAll(rm.txnum)
	lsn := appendTxRecord(rm.lm, opCommit, rm.txnum)
	rm.lm.Flush(lsn)
}

// Rollback undoes the changes of the transaction and ends it.
func (rm *RecoveryMgr) Rollback() {
	rm.undoUpdates()
	rm.bm.FlushAll(rm.txnum)
	lsn := appendTxRecord(rm.lm, opRollback, rm.txnum)
	rm.lm.Flush(lsn)
}

// undoUpdates undoes the changes of the transaction, the last one first. (The
// book's doRollback.)
func (rm *RecoveryMgr) undoUpdates() {
	it := rm.lm.Iterator()
	for it.HasNext() {
		r := readLogRecord(it.Next())
		if r.txnum == rm.txnum {
			if r.op == opStart {
				break
			}
			if r.op == opUpdate {
				undo(rm.bm, r, rm.txnum)
			}
		}
	}
}

// undo writes the old bytes of the update record r back into the block, for the
// transaction txnum. The undo has no log record. If the program crashes, Recover
// undoes the change again.
//
// Pin gives up after a while. Undo then tries again, since the transaction cannot
// end with a part of its changes.
func undo(bm *buffer.BufferMgr, r logRecord, txnum uint64) {
	b, ok := bm.Pin(r.blk)
	for !ok {
		b, ok = bm.Pin(r.blk)
	}
	b.SetRange(r.offset, r.old, txnum, 0)
	bm.Unpin(b)
}

// recoverTxnum is the number that Recover gives to the buffers that it changes.
// There are no transactions yet, so any number but 0 will do.
const recoverTxnum uint64 = 1

// Recover undoes the changes of the transactions that were neither committed nor
// rolled back when the program ended. The program calls it after each start,
// before its first transaction.
//
// Transactions are numbered from 1 again after a start. The checkpoint record
// keeps the records of earlier runs away from the next Recover.
//
// In the book this is a method of RecoveryMgr. It belongs to a transaction, whose
// number may be the number of a transaction of the run before.
func Recover(lm *log.LogMgr, bm *buffer.BufferMgr) {
	finished := make(map[uint64]bool)
	it := lm.Iterator()
	for it.HasNext() {
		r := readLogRecord(it.Next())
		if r.op == opCheckpoint {
			break
		}
		if r.op == opCommit || r.op == opRollback {
			finished[r.txnum] = true
		} else if r.op == opUpdate && !finished[r.txnum] {
			undo(bm, r, recoverTxnum)
		}
	}
	bm.FlushAll(recoverTxnum)
	lsn := appendCheckpoint(lm)
	lm.Flush(lsn)
}
