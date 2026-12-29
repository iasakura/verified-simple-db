package buffer

import (
	"sync"
	"testing"
	"time"

	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// newTestMgr returns a buffer manager with numbuffs buffers, and the file and
// log managers it uses, on a directory whose file "testfile" has nblocks blocks.
func newTestMgr(t *testing.T, nblocks int, numbuffs uint64) (*file.FileMgr, *log.LogMgr, *BufferMgr) {
	fm := file.NewFileMgr(t.TempDir())
	lm := log.NewLogMgr(fm, "logfile")
	for i := 0; i < nblocks; i++ {
		fm.Append("testfile")
	}
	return fm, lm, NewBufferMgr(fm, lm, numbuffs)
}

func block(n uint64) file.BlockId { return file.NewBlockId("testfile", n) }

func pin(t *testing.T, bm *BufferMgr, n uint64) *Buffer {
	t.Helper()
	b, ok := bm.Pin(block(n))
	if !ok {
		t.Fatalf("Pin(%d) failed", n)
	}
	return b
}

// onDisk returns the integer at offset of block n on disk.
func onDisk(fm *file.FileMgr, n uint64, offset uint64) uint64 {
	p := file.NewPage(fm.BlockSize())
	fm.Read(block(n), p)
	return p.GetInt(offset)
}

// TestBuffer is the book's BufferTest (Fig. 4.11): a change reaches the disk
// when the buffer is needed for another block, and not before.
func TestBuffer(t *testing.T) {
	fm, _, bm := newTestMgr(t, 5, 3)
	b1 := pin(t, bm, 1)
	n := b1.GetInt(80)
	b1.SetInt(80, n+1, 1, 0)
	bm.Unpin(b1)
	if got := onDisk(fm, 1, 80); got != 0 {
		t.Errorf("before the buffer is replaced, the disk holds %d, want 0", got)
	}
	// One of these pins writes block 1.
	b2 := pin(t, bm, 2)
	pin(t, bm, 3)
	pin(t, bm, 4)
	if got := onDisk(fm, 1, 80); got != 1 {
		t.Errorf("after the buffer is replaced, the disk holds %d, want 1", got)
	}
	bm.Unpin(b2)
	b2 = pin(t, bm, 1)
	if got := b2.GetInt(80); got != 1 {
		t.Errorf("GetInt = %d, want 1", got)
	}
	b2.SetInt(80, 9999, 1, 0) // stays in memory
	bm.Unpin(b2)
	if got := onDisk(fm, 1, 80); got != 1 {
		t.Errorf("the disk holds %d, want 1", got)
	}
}

// TestBufferMgr is the book's BufferMgrTest (Fig. 4.12).
func TestBufferMgr(t *testing.T) {
	_, _, bm := newTestMgr(t, 4, 3)
	bm.maxWait = 50 * time.Millisecond
	b0 := pin(t, bm, 0)
	b1 := pin(t, bm, 1)
	b2 := pin(t, bm, 2)
	bm.Unpin(b1)
	if got := pin(t, bm, 0); got != b0 {
		t.Errorf("block 0 has two buffers")
	}
	pin(t, bm, 1)
	if got := bm.Available(); got != 0 {
		t.Errorf("Available = %d, want 0", got)
	}
	start := time.Now()
	if _, ok := bm.Pin(block(3)); ok {
		t.Errorf("Pin(3) succeeded, with all the buffers pinned")
	}
	if waited := time.Since(start); waited < bm.maxWait {
		t.Errorf("Pin(3) gave up after %v, want %v", waited, bm.maxWait)
	}
	bm.Unpin(b2)
	pin(t, bm, 3)
}

// TestPinWaits checks that a waiting Pin gets the buffer that Unpin frees.
func TestPinWaits(t *testing.T) {
	_, _, bm := newTestMgr(t, 2, 1)
	b := pin(t, bm, 0)
	done := make(chan bool)
	go func() {
		_, ok := bm.Pin(block(1))
		done <- ok
	}()
	select {
	case <-done:
		t.Fatalf("Pin(1) returned while the only buffer was pinned")
	case <-time.After(20 * time.Millisecond):
	}
	bm.Unpin(b)
	if !<-done {
		t.Errorf("Pin(1) failed")
	}
}

// TestFlushAll checks that FlushAll writes the changes of one transaction, after
// their log records.
func TestFlushAll(t *testing.T) {
	fm, lm, bm := newTestMgr(t, 2, 2)
	b0, b1 := pin(t, bm, 0), pin(t, bm, 1)
	lsn := lm.Append([]byte("change of block 0"))
	b0.SetString(100, "hello", 1, lsn)
	b0.SetInt(80, 7, 1, 0) // without a log record
	b1.SetInt(80, 8, 2, 0)
	bm.FlushAll(1)
	if got := onDisk(fm, 0, 80); got != 7 {
		t.Errorf("after FlushAll(1), block 0 holds %d, want 7", got)
	}
	if got := onDisk(fm, 1, 80); got != 0 {
		t.Errorf("after FlushAll(1), block 1 holds %d, want 0", got)
	}
	if got := b0.GetString(100); got != "hello" {
		t.Errorf("GetString = %q, want %q", got, "hello")
	}
	// A new log manager sees only what is on disk.
	it := log.NewLogMgr(fm, "logfile").Iterator()
	if !it.HasNext() || string(it.Next()) != "change of block 0" {
		t.Errorf("block 0 is on disk and its log record is not")
	}
}

// TestConcurrent has more threads than buffers, each incrementing an integer of
// its own in every block.
func TestConcurrent(t *testing.T) {
	const threads, blocks, rounds = 8, 4, 20
	fm, _, bm := newTestMgr(t, blocks, 2)
	var wg sync.WaitGroup
	for i := uint64(0); i < threads; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for r := 0; r < rounds; r++ {
				for n := uint64(0); n < blocks; n++ {
					b, ok := bm.Pin(block(n))
					if !ok {
						t.Errorf("Pin(%d) failed", n)
						return
					}
					b.SetInt(8*i, b.GetInt(8*i)+1, i+1, 0)
					bm.Unpin(b)
				}
			}
		}()
	}
	wg.Wait()
	if got := bm.Available(); got != 2 {
		t.Errorf("Available = %d, want 2", got)
	}
	for i := uint64(0); i < threads; i++ {
		bm.FlushAll(i + 1)
	}
	for n := uint64(0); n < blocks; n++ {
		for i := uint64(0); i < threads; i++ {
			if got := onDisk(fm, n, 8*i); got != rounds {
				t.Errorf("block %d, thread %d: %d, want %d", n, i, got, rounds)
			}
		}
	}
}
