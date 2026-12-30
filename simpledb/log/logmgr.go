package log

import (
	"sync"

	"github.com/iasakura/verified-simple-db/simpledb/file"
)

// A LogMgr appends records to the log file, and writes them to disk when asked
// to (Flush) or when a block is full.
//
// A record is any byte slice that fits in a block with its length and the
// block's boundary: at most BlockSize - 2*IntSize bytes. A block holds its
// records from right to left, the newest first, each as Page.SetBytes stores
// it. The integer at offset 0, the boundary, is the offset of the newest one.
type LogMgr struct {
	// mu protects the fields below it and the contents of logpage. (In the
	// book only append is synchronized, although flush and iterator use the
	// same fields.)
	mu           *sync.Mutex
	fm           *file.FileMgr
	logfile      string
	logpage      *file.Page   // the contents of currentblk, with the records not yet on disk
	currentblk   file.BlockId // the last block of the log file
	latestLSN    uint64       // the LSN of the last record appended
	lastSavedLSN uint64       // the LSN of the last record on disk
}

// boundary returns the offset of the newest record of the log block in p, and
// the size of a block if there is none.
//
// The integer at offset 0 is 0 in a block that FileMgr.Append has just added.
// The book writes the block a second time, with the size of a block there. A
// crash between the two writes would leave a block whose boundary is 0, which
// the book's iterator reads as a sequence of records of length 0. Here a
// boundary of 0 means that the block has no records, and there is no second
// write.
func boundary(p *file.Page, blocksize uint64) uint64 {
	b := p.GetInt(0)
	if b == 0 {
		return blocksize
	}
	return b
}

// NewLogMgr returns the log manager of the log file logfile, which it creates,
// with one block, if it is empty.
func NewLogMgr(fm *file.FileMgr, logfile string) *LogMgr {
	logpage := file.NewPage(fm.BlockSize())
	logsize := fm.Length(logfile)
	var currentblk file.BlockId
	if logsize == 0 {
		currentblk = fm.Append(logfile)
	} else {
		currentblk = file.NewBlockId(logfile, logsize-1)
		fm.Read(currentblk, logpage)
	}
	return &LogMgr{
		mu:         new(sync.Mutex),
		fm:         fm,
		logfile:    logfile,
		logpage:    logpage,
		currentblk: currentblk,
	}
}

// Append adds the record logrec to the log and returns its LSN. The LSNs of a
// LogMgr are 1, 2, and so on. The record is not on disk until a Flush of its LSN
// returns. A record that does not fit in a block panics.
func (lm *LogMgr) Append(logrec []byte) uint64 {
	bytesneeded := uint64(len(logrec)) + file.IntSize
	if bytesneeded+file.IntSize > lm.fm.BlockSize() {
		// The book does not check this. A record a few bytes too large would
		// overwrite the boundary.
		panic("log: the record does not fit in a block")
	}
	lm.mu.Lock()
	b := boundary(lm.logpage, lm.fm.BlockSize())
	if b < bytesneeded+file.IntSize { // it does not fit: move to a new block
		lm.flush()
		lm.appendNewBlock()
		b = lm.fm.BlockSize()
	}
	recpos := b - bytesneeded
	lm.logpage.SetBytes(recpos, logrec)
	lm.logpage.SetInt(0, recpos)
	lm.latestLSN += 1
	lsn := lm.latestLSN
	lm.mu.Unlock()
	return lsn
}

// Flush returns once the record whose LSN is lsn, and all the records before
// it, are on disk.
func (lm *LogMgr) Flush(lsn uint64) {
	lm.mu.Lock()
	if lsn > lm.lastSavedLSN {
		lm.flush()
	}
	lm.mu.Unlock()
}

// Iterator returns an iterator over the records of the log, the newest first.
// It covers the records appended before the call. It also flushes them.
func (lm *LogMgr) Iterator() *LogIterator {
	lm.mu.Lock()
	lm.flush()
	it := newLogIterator(lm.fm, lm.currentblk)
	lm.mu.Unlock()
	return it
}

// appendNewBlock adds a block to the log file and makes it the current one,
// without records. mu is held.
func (lm *LogMgr) appendNewBlock() {
	lm.currentblk = lm.fm.Append(lm.logfile)
	lm.logpage.SetInt(0, lm.fm.BlockSize())
}

// flush writes logpage to disk. mu is held.
func (lm *LogMgr) flush() {
	lm.fm.Write(lm.currentblk, lm.logpage)
	lm.lastSavedLSN = lm.latestLSN
}
