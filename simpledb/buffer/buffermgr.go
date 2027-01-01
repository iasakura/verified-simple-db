package buffer

import (
	"sync"
	"time"

	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// maxWait is how long Pin waits for a buffer (the book's MAX_TIME).
const maxWait time.Duration = 10 * time.Second

// maxPins is the most pins a buffer can have.
const maxPins uint64 = 1<<64 - 1

// A BufferMgr has a fixed number of buffers, and assigns them to the blocks
// that its callers pin.
type BufferMgr struct {
	// mu protects numAvailable and the buffers.
	mu *sync.Mutex
	// unpinned is signalled when the last pin of a buffer goes away, and when a
	// Pin has waited for too long.
	unpinned     *sync.Cond
	bufferpool   []*Buffer
	numAvailable uint64        // the number of buffers that are not pinned
	maxWait      time.Duration // maxWait, except in tests
	fm           *file.FileMgr
}

// NewBufferMgr returns a buffer manager with numbuffs buffers.
func NewBufferMgr(fm *file.FileMgr, lm *log.LogMgr, numbuffs uint64) *BufferMgr {
	mu := new(sync.Mutex)
	var bufferpool []*Buffer
	for i := uint64(0); i < numbuffs; i++ {
		bufferpool = append(bufferpool, newBuffer(mu, fm, lm))
	}
	return &BufferMgr{
		mu:           mu,
		unpinned:     sync.NewCond(mu),
		bufferpool:   bufferpool,
		numAvailable: numbuffs,
		maxWait:      maxWait,
		fm:           fm,
	}
}

// Append adds a block of zeros at the end of the file filename, and returns it.
//
// The book's Transaction calls the Append of the file manager. Here the buffer
// manager does, while it holds mu: mu protects the versions of all blocks (in the
// proof), and the new block gets its first one.
func (bm *BufferMgr) Append(filename string) file.BlockId {
	bm.mu.Lock()
	blk := bm.fm.Append(filename)
	bm.mu.Unlock()
	return blk
}

// Available returns the number of buffers that are not pinned.
func (bm *BufferMgr) Available() uint64 {
	bm.mu.Lock()
	n := bm.numAvailable
	bm.mu.Unlock()
	return n
}

// FlushAll writes the pages that the transaction txnum changed last to disk.
func (bm *BufferMgr) FlushAll(txnum uint64) {
	bm.mu.Lock()
	for _, b := range bm.bufferpool {
		if b.txnum == txnum {
			b.flush()
		}
	}
	bm.mu.Unlock()
}

// Unpin takes back one Pin of the buffer b.
func (bm *BufferMgr) Unpin(b *Buffer) {
	bm.mu.Lock()
	b.pins -= 1
	if b.pins == 0 {
		bm.numAvailable += 1
		bm.unpinned.Broadcast()
	}
	bm.mu.Unlock()
}

// Pin returns the buffer of block blk, and true. If there is no buffer for blk,
// it waits until there is one. If this takes too long, the threads may be
// waiting for each other, and Pin returns false (where the book's pin throws
// BufferAbortException).
//
// A wait of a sync.Cond has no time limit, unlike Java's. So a timer wakes the
// waiting threads when the time is over. The timer takes mu, so that it cannot
// fire between the test of the loop and the wait.
func (bm *BufferMgr) Pin(blk file.BlockId) (*Buffer, bool) {
	bm.mu.Lock()
	b := bm.tryToPin(blk)
	if b == nil {
		start := time.Now()
		timer := time.AfterFunc(bm.maxWait, func() {
			bm.mu.Lock()
			bm.unpinned.Broadcast()
			bm.mu.Unlock()
		})
		for b == nil && time.Since(start) < bm.maxWait {
			bm.unpinned.Wait()
			b = bm.tryToPin(blk)
		}
		timer.Stop()
	}
	bm.mu.Unlock()
	return b, b != nil
}

// tryToPin pins the buffer of blk and returns it. If no buffer is assigned to
// blk, it assigns one that is not pinned. If there is none, it returns nil. mu
// is held.
func (bm *BufferMgr) tryToPin(blk file.BlockId) *Buffer {
	b := bm.findExistingBuffer(blk)
	if b == nil {
		b = bm.chooseUnpinnedBuffer()
		if b == nil {
			return nil
		}
		b.assignToBlock(blk)
	}
	if b.pins == maxPins {
		// The book does not check this. One more pin would make pins 0. No
		// program lives long enough to get here.
		return nil
	}
	if b.pins == 0 {
		bm.numAvailable -= 1
	}
	b.pins += 1
	return b
}

// findExistingBuffer returns the buffer assigned to blk, or nil. mu is held.
func (bm *BufferMgr) findExistingBuffer(blk file.BlockId) *Buffer {
	for _, b := range bm.bufferpool {
		if b.assigned && b.blk == blk {
			return b
		}
	}
	return nil
}

// chooseUnpinnedBuffer returns the first buffer that is not pinned, or nil. mu
// is held.
func (bm *BufferMgr) chooseUnpinnedBuffer() *Buffer {
	for _, b := range bm.bufferpool {
		if b.pins == 0 {
			return b
		}
	}
	return nil
}
