package log

import "github.com/iasakura/verified-simple-db/simpledb/file"

// A LogIterator goes through the records of the log, the newest first: from
// left to right in a block, then on to the block before it. One goroutine at a
// time can use it.
//
// Every block but the last has a record, since LogMgr adds a block only when a
// record does not fit in the last one, and any record fits in an empty block.
type LogIterator struct {
	fm         *file.FileMgr
	blk        file.BlockId
	p          *file.Page // the contents of blk
	currentpos uint64     // the offset in p of the next record
}

// newLogIterator returns an iterator that starts at the newest record of blk.
func newLogIterator(fm *file.FileMgr, blk file.BlockId) *LogIterator {
	it := &LogIterator{fm: fm, p: file.NewPage(fm.BlockSize())}
	it.moveToBlock(blk)
	return it
}

// HasNext reports whether there is another record.
func (it *LogIterator) HasNext() bool {
	return it.currentpos < it.fm.BlockSize() || it.blk.Number > 0
}

// Next returns the next record. HasNext must be true.
func (it *LogIterator) Next() []byte {
	if it.currentpos == it.fm.BlockSize() {
		it.moveToBlock(file.NewBlockId(it.blk.Filename, it.blk.Number-1))
	}
	rec := it.p.GetBytes(it.currentpos)
	it.currentpos += file.IntSize + uint64(len(rec))
	return rec
}

// moveToBlock reads blk and goes to its newest record.
func (it *LogIterator) moveToBlock(blk file.BlockId) {
	it.fm.Read(blk, it.p)
	it.blk = blk
	it.currentpos = boundary(it.p, it.fm.BlockSize())
}
