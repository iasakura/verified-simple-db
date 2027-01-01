package tx

import (
	"github.com/iasakura/verified-simple-db/simpledb/buffer"
	"github.com/iasakura/verified-simple-db/simpledb/file"
)

// maxPins is the most pins a transaction can have on a block.
const maxPins uint64 = 1<<64 - 1

// A bufferList has the buffers of the blocks that one transaction has pinned.
// Only the thread of the transaction uses it.
type bufferList struct {
	bm *buffer.BufferMgr
	// buffers has the buffer of each pinned block. The bufferList has one pin of
	// the buffer, however many pins the transaction has on the block. (The book's
	// BufferList has as many as the transaction.)
	buffers map[file.BlockId]*buffer.Buffer
	// pins is how many times the transaction has pinned each block. (The book has
	// a list of blocks, with a block as many times as it is pinned.)
	pins map[file.BlockId]uint64
}

func newBufferList(bm *buffer.BufferMgr) *bufferList {
	return &bufferList{
		bm:      bm,
		buffers: make(map[file.BlockId]*buffer.Buffer),
		pins:    make(map[file.BlockId]uint64),
	}
}

// getBuffer returns the buffer of the pinned block blk.
func (bl *bufferList) getBuffer(blk file.BlockId) *buffer.Buffer {
	return bl.buffers[blk]
}

// pin pins blk once more. It returns false if the buffer manager could not give
// it a buffer in time.
func (bl *bufferList) pin(blk file.BlockId) bool {
	n := bl.pins[blk] // 0 if blk is not pinned
	if n == maxPins {
		// The book does not check this. No program lives long enough to get here.
		return false
	}
	if n == 0 {
		b, ok := bl.bm.Pin(blk)
		if !ok {
			return false
		}
		bl.buffers[blk] = b
	}
	bl.pins[blk] = n + 1
	return true
}

// unpin takes back one pin of blk, which is pinned.
func (bl *bufferList) unpin(blk file.BlockId) {
	n := bl.pins[blk]
	if n > 1 {
		bl.pins[blk] = n - 1
		return
	}
	bl.bm.Unpin(bl.buffers[blk])
	delete(bl.buffers, blk)
	delete(bl.pins, blk)
}

// unpinAll takes back all pins.
func (bl *bufferList) unpinAll() {
	for _, b := range bl.buffers {
		bl.bm.Unpin(b)
	}
	clear(bl.buffers)
	clear(bl.pins)
}
