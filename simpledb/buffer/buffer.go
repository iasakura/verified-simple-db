// Package buffer is SimpleDB's buffer manager (Sciore, ch. 4,
// simpledb.buffer): Buffer and BufferMgr.
package buffer

import (
	"sync"

	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// A Buffer holds the contents of one block in memory. BufferMgr.Pin returns
// the buffer of a block, and the buffer stays assigned to this block until the
// caller unpins it.
//
// The book's Buffer hands out its page (contents), and the caller tells it
// about a change afterwards (setModified). Its setModified is not synchronized,
// although flushAll, which another thread may be running, reads the fields that
// setModified writes. Here a Buffer reads and writes its page itself, with the
// mutex of the buffer manager held: SetInt and SetString are the book's setInt
// or setString of the page and setModified, in one step for the other threads.
type Buffer struct {
	// mu is the mutex of the BufferMgr. It protects the fields below lm and the
	// contents of the page.
	mu       *sync.Mutex
	fm       *file.FileMgr
	lm       *log.LogMgr
	contents *file.Page
	assigned bool         // whether the buffer has a block (the book's blk != null)
	blk      file.BlockId // the block, if assigned
	pins     uint64       // the number of Pins without their Unpin
	// txnum is the transaction that last changed the page since the page was
	// read or written, and 0 if there is none. (The book uses -1. Its
	// transactions are numbered from 1.)
	txnum uint64
	// lsn is the largest LSN given with these changes, and 0 if there is none.
	lsn uint64
}

// newBuffer returns a buffer without a block.
func newBuffer(mu *sync.Mutex, fm *file.FileMgr, lm *log.LogMgr) *Buffer {
	return &Buffer{
		mu:       mu,
		fm:       fm,
		lm:       lm,
		contents: file.NewPage(fm.BlockSize()),
	}
}

// GetInt returns the integer at offset of the page. The buffer must be pinned.
func (b *Buffer) GetInt(offset uint64) uint64 {
	b.mu.Lock()
	n := b.contents.GetInt(offset)
	b.mu.Unlock()
	return n
}

// GetString returns the string at offset of the page. The buffer must be
// pinned.
func (b *Buffer) GetString(offset uint64) string {
	b.mu.Lock()
	s := b.contents.GetString(offset)
	b.mu.Unlock()
	return s
}

// SetInt writes the integer n at offset of the page, for the transaction
// txnum. The buffer must be pinned. lsn is the LSN of the log record of the
// change, or 0 if the change has none (the book uses a negative number). The
// page does not reach the disk before this record does.
func (b *Buffer) SetInt(offset uint64, n uint64, txnum uint64, lsn uint64) {
	b.mu.Lock()
	b.contents.SetInt(offset, n)
	b.setModified(txnum, lsn)
	b.mu.Unlock()
}

// SetString is SetInt for the string s.
func (b *Buffer) SetString(offset uint64, s string, txnum uint64, lsn uint64) {
	b.mu.Lock()
	b.contents.SetString(offset, s)
	b.setModified(txnum, lsn)
	b.mu.Unlock()
}

// GetRange returns a copy of the length bytes at offset of the page. The buffer
// must be pinned.
func (b *Buffer) GetRange(offset uint64, length uint64) []byte {
	b.mu.Lock()
	bs := b.contents.GetRange(offset, length)
	b.mu.Unlock()
	return bs
}

// SetRange is SetInt for the bytes bs.
func (b *Buffer) SetRange(offset uint64, bs []byte, txnum uint64, lsn uint64) {
	b.mu.Lock()
	b.contents.SetRange(offset, bs)
	b.setModified(txnum, lsn)
	b.mu.Unlock()
}

// setModified records a change of the page. mu is held.
//
// The book keeps the last LSN that is not negative, which is the largest one if
// the changes of a page come in the order of their log records. Here lsn is the
// largest one in any order.
func (b *Buffer) setModified(txnum uint64, lsn uint64) {
	b.txnum = txnum
	if lsn > b.lsn {
		b.lsn = lsn
	}
}

// assignToBlock writes the page to its block, if it has changed, and reads blk
// into it. mu is held, and the buffer is not pinned.
func (b *Buffer) assignToBlock(blk file.BlockId) {
	b.flush()
	b.fm.Read(blk, b.contents)
	b.blk = blk
	b.assigned = true
}

// flush writes the page to its block, if it has changed, after the log records
// of the changes. mu is held.
func (b *Buffer) flush() {
	if b.txnum != 0 {
		b.lm.Flush(b.lsn)
		b.fm.Write(b.blk, b.contents)
		b.txnum = 0
		b.lsn = 0
	}
}
