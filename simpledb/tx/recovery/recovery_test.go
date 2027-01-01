package recovery

import (
	"reflect"
	"strings"
	"testing"

	"github.com/iasakura/verified-simple-db/simpledb/buffer"
	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// A run is one run of the program. A crash ends it: what is only in its memory
// is lost, and another run starts on the same directory.
type run struct {
	t  *testing.T
	fm *file.FileMgr
	lm *log.LogMgr
	bm *buffer.BufferMgr
}

// start starts a run on dir, whose file "testfile" gets nblocks blocks more.
func start(t *testing.T, dir string, nblocks int) *run {
	fm := file.NewFileMgr(dir)
	for i := 0; i < nblocks; i++ {
		fm.Append("testfile")
	}
	lm := log.NewLogMgr(fm, "logfile")
	bm := buffer.NewBufferMgr(fm, lm, 3)
	Recover(lm, bm)
	return &run{t: t, fm: fm, lm: lm, bm: bm}
}

func (r *run) begin(txnum uint64) *RecoveryMgr { return NewRecoveryMgr(txnum, r.lm, r.bm) }

func block(n uint64) file.BlockId { return file.NewBlockId("testfile", n) }

func (r *run) pin(n uint64) *buffer.Buffer {
	r.t.Helper()
	b, ok := r.bm.Pin(block(n))
	if !ok {
		r.t.Fatalf("Pin(%d) failed", n)
	}
	return b
}

func (r *run) setInt(rm *RecoveryMgr, n uint64, offset uint64, v uint64) {
	r.t.Helper()
	b := r.pin(n)
	rm.SetInt(b, block(n), offset, v)
	r.bm.Unpin(b)
}

func (r *run) setString(rm *RecoveryMgr, n uint64, offset uint64, s string) {
	r.t.Helper()
	b := r.pin(n)
	rm.SetString(b, block(n), offset, s)
	r.bm.Unpin(b)
}

func (r *run) wantInt(n uint64, offset uint64, want uint64) {
	r.t.Helper()
	b := r.pin(n)
	if got := b.GetInt(offset); got != want {
		r.t.Errorf("the integer at %d of block %d is %d, want %d", offset, n, got, want)
	}
	r.bm.Unpin(b)
}

func (r *run) wantString(n uint64, offset uint64, want string) {
	r.t.Helper()
	b := r.pin(n)
	if got := b.GetString(offset); got != want {
		r.t.Errorf("the string at %d of block %d is %q, want %q", offset, n, got, want)
	}
	r.bm.Unpin(b)
}

// writeAll writes the changed page of the transaction txnum to disk, as the
// buffer manager may do at any time.
func (r *run) writeAll(txnum uint64) { r.bm.FlushAll(txnum) }

func TestLogRecords(t *testing.T) {
	r := start(t, t.TempDir(), 0)
	want := []logRecord{
		{op: opCheckpoint},
		{op: opStart, txnum: 7},
		{op: opUpdate, txnum: 7, blk: block(3), offset: 80, old: []byte("old bytes")},
		{op: opUpdate, txnum: 8, blk: file.NewBlockId("", 0), offset: 0, old: []byte{}},
		{op: opCommit, txnum: 7},
		{op: opRollback, txnum: 8},
	}
	appendTxRecord(r.lm, opStart, 7)
	appendUpdate(r.lm, 7, block(3), 80, []byte("old bytes"))
	appendUpdate(r.lm, 8, file.NewBlockId("", 0), 0, nil)
	appendTxRecord(r.lm, opCommit, 7)
	appendTxRecord(r.lm, opRollback, 8)
	it := r.lm.Iterator()
	for i := len(want) - 1; i >= 0; i-- {
		if got := readLogRecord(it.Next()); !reflect.DeepEqual(got, want[i]) {
			t.Errorf("record %d is %+v, want %+v", i, got, want[i])
		}
	}
	if it.HasNext() {
		t.Error("the log has more records")
	}
}

// TestRecovery is the book's RecoveryTest: a rollback and a recovery restore the
// values from before the changes.
func TestRecovery(t *testing.T) {
	dir := t.TempDir()
	r := start(t, dir, 2)
	tx1, tx2 := r.begin(1), r.begin(2)
	r.setInt(tx1, 0, 0, 10)
	r.setString(tx1, 0, 40, "abc")
	r.setInt(tx2, 1, 0, 20)
	r.setString(tx2, 1, 40, "def")
	tx1.Commit()
	tx2.Commit()

	tx3, tx4 := r.begin(3), r.begin(4)
	r.setInt(tx3, 0, 0, 110)
	r.setString(tx3, 0, 40, "uvw")
	r.setInt(tx4, 1, 0, 120)
	r.setString(tx4, 1, 40, "xyz")
	r.writeAll(3)
	r.writeAll(4)
	tx3.Rollback()
	r.wantInt(0, 0, 10)
	r.wantString(0, 40, "abc")
	r.wantInt(1, 0, 120)
	r.wantString(1, 40, "xyz")

	r = start(t, dir, 0)
	r.wantInt(0, 0, 10)
	r.wantString(0, 40, "abc")
	r.wantInt(1, 0, 20)
	r.wantString(1, 40, "def")
}

// TestRollbackBytes: a rollback restores the bytes that a longer string has
// overwritten after the old string, not only the old string.
func TestRollbackBytes(t *testing.T) {
	r := start(t, t.TempDir(), 1)
	tx1 := r.begin(1)
	r.setString(tx1, 0, 40, "abc")
	r.setInt(tx1, 0, 51, 77)
	tx1.Commit()
	tx2 := r.begin(2)
	r.setString(tx2, 0, 40, strings.Repeat("x", 100))
	r.setInt(tx2, 0, 40, 5)
	tx2.Rollback()
	r.wantString(0, 40, "abc")
	r.wantInt(0, 51, 77)
}

// TestRecoverNumbers: the transactions of two runs have the same numbers. Recover
// does not take a commit of an earlier run for one of the last run.
func TestRecoverNumbers(t *testing.T) {
	dir := t.TempDir()
	r := start(t, dir, 1)
	tx := r.begin(1)
	r.setInt(tx, 0, 0, 1)
	tx.Commit()

	r = start(t, dir, 0)
	tx = r.begin(1)
	r.setInt(tx, 0, 0, 2)
	r.writeAll(1)

	r = start(t, dir, 0)
	r.wantInt(0, 0, 1)
	tx = r.begin(1)
	r.setInt(tx, 0, 0, 3)
	tx.Commit()

	r = start(t, dir, 0)
	r.wantInt(0, 0, 3)
}

// TestRecoverAfterRollback: an update that was undone by a rollback is not
// undone again, since later transactions may have changed the block.
func TestRecoverAfterRollback(t *testing.T) {
	dir := t.TempDir()
	r := start(t, dir, 1)
	tx1 := r.begin(1)
	r.setInt(tx1, 0, 0, 1)
	tx1.Rollback()
	tx2 := r.begin(2)
	r.setInt(tx2, 0, 0, 2)
	tx2.Commit()

	r = start(t, dir, 0)
	r.wantInt(0, 0, 2)
}

// TestRecoverCheckpoint: an update that an earlier Recover has undone is not
// undone again, since later transactions may have changed the block.
func TestRecoverCheckpoint(t *testing.T) {
	dir := t.TempDir()
	r := start(t, dir, 1)
	tx := r.begin(2)
	r.setInt(tx, 0, 0, 1)
	r.writeAll(2)

	r = start(t, dir, 0)
	r.wantInt(0, 0, 0)
	tx = r.begin(1)
	r.setInt(tx, 0, 0, 2)
	tx.Commit()

	r = start(t, dir, 0)
	r.wantInt(0, 0, 2)
}
