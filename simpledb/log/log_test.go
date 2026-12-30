package log

import (
	"bytes"
	"fmt"
	"sync"
	"testing"

	"github.com/iasakura/verified-simple-db/simpledb/file"
)

const logfile = "simpledb.log"

// record is the book's createLogRecord (Fig. 4.5): a string, then an integer.
func record(i int) []byte {
	s := fmt.Sprintf("record%d", i)
	npos := file.MaxLength(uint64(len(s)))
	b := make([]byte, npos+file.IntSize)
	p := file.NewPageFromBytes(b)
	p.SetString(0, s)
	p.SetInt(npos, uint64(i+100))
	return b
}

func collect(it *LogIterator) [][]byte {
	var recs [][]byte
	for it.HasNext() {
		recs = append(recs, it.Next())
	}
	return recs
}

// checkRecords checks that the log has the records from to 1, newest first.
func checkRecords(t *testing.T, lm *LogMgr, from int) {
	t.Helper()
	recs := collect(lm.Iterator())
	if len(recs) != from {
		t.Fatalf("the log has %d records, want %d", len(recs), from)
	}
	for k, rec := range recs {
		if want := record(from - k); !bytes.Equal(rec, want) {
			t.Fatalf("record %d from the end is %q, want %q", k, rec, want)
		}
	}
}

// TestLog is the book's LogTest (Fig. 4.5), with enough records for several
// blocks.
func TestLog(t *testing.T) {
	fm := file.NewFileMgr(t.TempDir())
	lm := NewLogMgr(fm, logfile)
	checkRecords(t, lm, 0)
	for i := 1; i <= 1000; i++ {
		if lsn := lm.Append(record(i)); lsn != uint64(i) {
			t.Fatalf("Append = %d, want %d", lsn, i)
		}
		if i == 35 || i == 500 {
			checkRecords(t, lm, i)
		}
	}
	lm.Flush(65)
	checkRecords(t, lm, 1000)
	if n := fm.Length(logfile); n < 3 {
		t.Errorf("the log has %d blocks; the test needs several", n)
	}
}

// TestReopen reads the log through a new LogMgr, as after a restart: the
// records flushed are there, and appending goes on after them.
func TestReopen(t *testing.T) {
	dir := t.TempDir()
	lm := NewLogMgr(file.NewFileMgr(dir), logfile)
	for i := 1; i <= 300; i++ {
		lm.Append(record(i))
	}
	lm.Flush(300)
	lm.Append(record(301)) // not flushed

	lm = NewLogMgr(file.NewFileMgr(dir), logfile)
	checkRecords(t, lm, 300)
	if lsn := lm.Append(record(301)); lsn != 1 {
		t.Errorf("the first LSN of a LogMgr is %d, want 1", lsn)
	}
	checkRecords(t, lm, 301)
}

// TestFlushOnlyIfNeeded checks that Flush of a record already on disk does not
// write the records after it.
func TestFlushOnlyIfNeeded(t *testing.T) {
	dir := t.TempDir()
	lm := NewLogMgr(file.NewFileMgr(dir), logfile)
	lsn := lm.Append(record(1))
	lm.Flush(lsn)
	lm.Append(record(2))
	lm.Flush(lsn)
	checkRecords(t, NewLogMgr(file.NewFileMgr(dir), logfile), 1)
}

// TestCrashAfterNewBlock is a crash just after a block is added to the log
// file: its last block is zero.
func TestCrashAfterNewBlock(t *testing.T) {
	dir := t.TempDir()
	fm := file.NewFileMgr(dir)
	lm := NewLogMgr(fm, logfile)
	for i := 1; i <= 10; i++ {
		lm.Append(record(i))
	}
	lm.Flush(10)
	fm.Append(logfile)

	lm = NewLogMgr(file.NewFileMgr(dir), logfile)
	checkRecords(t, lm, 10)
	n := fm.Length(logfile)
	for i := 11; i <= 20; i++ {
		lm.Append(record(i))
	}
	checkRecords(t, lm, 20)
	if got := fm.Length(logfile); got != n {
		t.Errorf("the log has %d blocks, want %d: the zero block is not used", got, n)
	}
}

// TestRecordSizes appends the largest record, which takes a block, and empty
// ones.
func TestRecordSizes(t *testing.T) {
	fm := file.NewFileMgr(t.TempDir())
	lm := NewLogMgr(fm, logfile)
	largest := bytes.Repeat([]byte{7}, int(fm.BlockSize()-2*file.IntSize))
	want := [][]byte{largest, {}, largest, {}, {1}}
	for _, rec := range want {
		lm.Append(rec)
	}
	got := collect(lm.Iterator())
	if len(got) != len(want) {
		t.Fatalf("the log has %d records, want %d", len(got), len(want))
	}
	for k, rec := range got {
		if !bytes.Equal(rec, want[len(want)-1-k]) {
			t.Errorf("record %d from the end has %d bytes, want %d", k, len(rec), len(want[len(want)-1-k]))
		}
	}
}

// TestTooLargeRecordPanics appends records that are too large by one byte (its
// position in the block would overlap the boundary) and by a block. The log
// stays as it was.
func TestTooLargeRecordPanics(t *testing.T) {
	fm := file.NewFileMgr(t.TempDir())
	lm := NewLogMgr(fm, logfile)
	lm.Append(record(1))
	for _, size := range []uint64{fm.BlockSize() - 2*file.IntSize + 1, 2 * fm.BlockSize()} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("Append of a record of %d bytes did not panic", size)
				}
			}()
			lm.Append(make([]byte, size))
		}()
	}
	checkRecords(t, lm, 1)
}

// TestConcurrent appends, flushes and iterates from several goroutines.
func TestConcurrent(t *testing.T) {
	lm := NewLogMgr(file.NewFileMgr(t.TempDir()), logfile)
	const threads, per = 8, 50
	var mu sync.Mutex
	seen := make(map[uint64]bool)
	var wg sync.WaitGroup
	for i := 0; i < threads; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < per; j++ {
				rec := record(i*per + j)
				lsn := lm.Append(rec)
				lm.Flush(lsn)
				found := false
				for it := lm.Iterator(); it.HasNext(); {
					found = bytes.Equal(it.Next(), rec) || found
				}
				if !found {
					t.Errorf("record %d is not in the log after its Append", lsn)
				}
				mu.Lock()
				if seen[lsn] {
					t.Errorf("LSN %d given twice", lsn)
				}
				seen[lsn] = true
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	if got := len(collect(lm.Iterator())); got != threads*per {
		t.Errorf("the log has %d records, want %d", got, threads*per)
	}
}
