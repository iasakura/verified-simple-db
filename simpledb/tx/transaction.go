package tx

import (
	"github.com/iasakura/verified-simple-db/simpledb/buffer"
	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/tx/concurrency"
	"github.com/iasakura/verified-simple-db/simpledb/tx/recovery"
)

// A Transaction reads and changes blocks. To the other transactions, all its reads
// and changes happen at one instant, in Commit, or its changes never happen.
//
// Only one thread uses a transaction. After Commit or Rollback, nothing may use
// it any more.
//
// A method that returns false could not get a lock or a buffer in time. Other
// transactions may be waiting for the locks of this one, so the caller should call
// Rollback. (The book's methods throw LockAbortException and
// BufferAbortException.)
type Transaction struct {
	fm          *file.FileMgr
	bm          *buffer.BufferMgr
	recoveryMgr *recovery.RecoveryMgr
	concurMgr   *concurrency.ConcurrencyMgr
	buffers     *bufferList
}

// endOfFileNumber is the number of a block that no file has. The locks on this
// block of a file protect the length of the file.
const endOfFileNumber uint64 = 1<<64 - 1

func endOfFile(filename string) file.BlockId {
	return file.NewBlockId(filename, endOfFileNumber)
}

// Commit ends the transaction. When it returns, a crash does not undo the changes
// of the transaction any more.
func (tx *Transaction) Commit() {
	tx.recoveryMgr.Commit()
	tx.concurMgr.Release()
	tx.buffers.unpinAll()
}

// Rollback undoes the changes of the transaction and ends it. The blocks that it
// has appended stay, and hold zeros.
func (tx *Transaction) Rollback() {
	tx.recoveryMgr.Rollback()
	tx.concurMgr.Release()
	tx.buffers.unpinAll()
}

// Pin keeps the block blk in a buffer until Unpin, or the end of the transaction.
// A block can be pinned more than once.
func (tx *Transaction) Pin(blk file.BlockId) bool {
	return tx.buffers.pin(blk)
}

// Unpin takes back one Pin of the block blk.
func (tx *Transaction) Unpin(blk file.BlockId) {
	tx.buffers.unpin(blk)
}

// GetInt returns the integer at offset of the block blk, which must be pinned.
func (tx *Transaction) GetInt(blk file.BlockId, offset uint64) (uint64, bool) {
	if !tx.concurMgr.SLock(blk) {
		return 0, false
	}
	return tx.buffers.getBuffer(blk).GetInt(offset), true
}

// GetString returns the string at offset of the block blk, which must be pinned.
func (tx *Transaction) GetString(blk file.BlockId, offset uint64) (string, bool) {
	if !tx.concurMgr.SLock(blk) {
		return "", false
	}
	return tx.buffers.getBuffer(blk).GetString(offset), true
}

// SetInt writes the integer n at offset of the block blk, which must be pinned.
//
// The book's setInt has a parameter okToLog, which says whether a Rollback undoes
// the change. Here it always does.
func (tx *Transaction) SetInt(blk file.BlockId, offset uint64, n uint64) bool {
	if !tx.concurMgr.XLock(blk) {
		return false
	}
	tx.recoveryMgr.SetInt(tx.buffers.getBuffer(blk), blk, offset, n)
	return true
}

// SetString is SetInt for the string s.
func (tx *Transaction) SetString(blk file.BlockId, offset uint64, s string) bool {
	if !tx.concurMgr.XLock(blk) {
		return false
	}
	tx.recoveryMgr.SetString(tx.buffers.getBuffer(blk), blk, offset, s)
	return true
}

// Size returns the number of blocks of the file filename.
func (tx *Transaction) Size(filename string) (uint64, bool) {
	if !tx.concurMgr.SLock(endOfFile(filename)) {
		return 0, false
	}
	return tx.fm.Length(filename), true
}

// Append adds a block of zeros at the end of the file filename, and returns it.
// Other transactions see the new length of the file after the end of this one,
// even if it ends with Rollback.
func (tx *Transaction) Append(filename string) (file.BlockId, bool) {
	if !tx.concurMgr.XLock(endOfFile(filename)) {
		return file.BlockId{}, false
	}
	return tx.bm.Append(filename), true
}

// BlockSize returns the size of a block.
func (tx *Transaction) BlockSize() uint64 {
	return tx.fm.BlockSize()
}

// AvailableBuffers returns the number of buffers that are not pinned.
func (tx *Transaction) AvailableBuffers() uint64 {
	return tx.bm.Available()
}
