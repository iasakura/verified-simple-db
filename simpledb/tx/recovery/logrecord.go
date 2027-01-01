package recovery

import (
	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// The kinds of log records. (The book has SETINT = 4 and SETSTRING = 5 in place
// of opUpdate.)
const (
	opCheckpoint uint64 = 0
	opStart      uint64 = 1
	opCommit     uint64 = 2
	opRollback   uint64 = 3
	opUpdate     uint64 = 4
)

// A logRecord is a record of the log. (The book has an interface LogRecord, and
// a class for each kind.)
//
// An update record holds the bytes that a change has overwritten. The book's
// SETSTRING record holds the old string instead. A rollback then leaves the
// bytes after the old string as they are, although the new string has
// overwritten them if it was longer.
type logRecord struct {
	op    uint64
	txnum uint64 // the transaction, and 0 in a checkpoint record

	// Only an update record has the fields below.
	blk    file.BlockId // the block that the transaction changed
	offset uint64       // where the change starts in blk
	old    []byte       // the bytes there before the change
}

// readLogRecord returns the log record that is stored as the bytes bs. (The
// book's createLogRecord.)
func readLogRecord(bs []byte) logRecord {
	p := file.NewPageFromBytes(bs)
	op := p.GetInt(0)
	if op == opCheckpoint {
		return logRecord{op: op}
	}
	txnum := p.GetInt(8)
	if op != opUpdate {
		return logRecord{op: op, txnum: txnum}
	}
	filename := p.GetString(16)
	pos := 16 + file.MaxLength(uint64(len(filename)))
	blk := file.NewBlockId(filename, p.GetInt(pos))
	offset := p.GetInt(pos + 8)
	old := p.GetBytes(pos + 16)
	return logRecord{op: op, txnum: txnum, blk: blk, offset: offset, old: old}
}

// appendCheckpoint appends a checkpoint record to the log, and returns its LSN.
func appendCheckpoint(lm *log.LogMgr) uint64 {
	p := file.NewPage(8)
	p.SetInt(0, opCheckpoint)
	return lm.Append(p.GetRange(0, 8))
}

// appendTxRecord appends the record of the kind op (opStart, opCommit or
// opRollback) of the transaction txnum to the log, and returns its LSN.
func appendTxRecord(lm *log.LogMgr, op uint64, txnum uint64) uint64 {
	p := file.NewPage(16)
	p.SetInt(0, op)
	p.SetInt(8, txnum)
	return lm.Append(p.GetRange(0, 16))
}

// appendUpdate appends the update record of the transaction txnum to the log
// whose other fields are blk, offset and old, and returns its LSN. A record that
// does not fit in a block of the log panics.
func appendUpdate(lm *log.LogMgr, txnum uint64, blk file.BlockId, offset uint64, old []byte) uint64 {
	pos := 16 + file.MaxLength(uint64(len(blk.Filename)))
	size := pos + 16 + file.MaxLength(uint64(len(old)))
	p := file.NewPage(size)
	p.SetInt(0, opUpdate)
	p.SetInt(8, txnum)
	p.SetString(16, blk.Filename)
	p.SetInt(pos, blk.Number)
	p.SetInt(pos+8, offset)
	p.SetBytes(pos+16, old)
	return lm.Append(p.GetRange(0, size))
}
