package tx

import (
	"sync"
	"testing"
	"testing/synctest"
	"time"

	"github.com/iasakura/verified-simple-db/simpledb/buffer"
	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
)

// start starts a run of the program on dir, with numbuffs buffers.
func start(dir string, numbuffs uint64) *TransactionMgr {
	fm := file.NewFileMgr(dir)
	lm := log.NewLogMgr(fm, "logfile")
	return NewTransactionMgr(fm, lm, buffer.NewBufferMgr(fm, lm, numbuffs))
}

// A testTx is a transaction whose operations must all succeed.
type testTx struct {
	t *testing.T
	*Transaction
}

func begin(t *testing.T, tm *TransactionMgr) testTx { return testTx{t, tm.NewTransaction()} }

func (tx testTx) pin(blk file.BlockId) {
	tx.t.Helper()
	if !tx.Pin(blk) {
		tx.t.Fatalf("Pin(%v) failed", blk)
	}
}

func (tx testTx) setInt(blk file.BlockId, offset uint64, n uint64) {
	tx.t.Helper()
	if !tx.SetInt(blk, offset, n) {
		tx.t.Fatalf("SetInt(%v, %d, %d) failed", blk, offset, n)
	}
}

func (tx testTx) setString(blk file.BlockId, offset uint64, s string) {
	tx.t.Helper()
	if !tx.SetString(blk, offset, s) {
		tx.t.Fatalf("SetString(%v, %d, %q) failed", blk, offset, s)
	}
}

func (tx testTx) wantInt(blk file.BlockId, offset uint64, want uint64) {
	tx.t.Helper()
	if got, ok := tx.GetInt(blk, offset); !ok || got != want {
		tx.t.Errorf("GetInt(%v, %d) = %d, %v, want %d", blk, offset, got, ok, want)
	}
}

func (tx testTx) wantString(blk file.BlockId, offset uint64, want string) {
	tx.t.Helper()
	if got, ok := tx.GetString(blk, offset); !ok || got != want {
		tx.t.Errorf("GetString(%v, %d) = %q, %v, want %q", blk, offset, got, ok, want)
	}
}

func (tx testTx) wantSize(filename string, want uint64) {
	tx.t.Helper()
	if got, ok := tx.Size(filename); !ok || got != want {
		tx.t.Errorf("Size(%q) = %d, %v, want %d", filename, got, ok, want)
	}
}

func (tx testTx) append(filename string, want uint64) file.BlockId {
	tx.t.Helper()
	blk, ok := tx.Append(filename)
	if !ok || blk != file.NewBlockId(filename, want) {
		tx.t.Fatalf("Append(%q) = %v, %v, want block %d", filename, blk, ok, want)
	}
	return blk
}

// newBlocks commits n blocks of zeros to the file "testfile".
func newBlocks(t *testing.T, tm *TransactionMgr, n uint64) []file.BlockId {
	t.Helper()
	tx := begin(t, tm)
	var blks []file.BlockId
	for i := uint64(0); i < n; i++ {
		blks = append(blks, tx.append("testfile", i))
	}
	tx.Commit()
	return blks
}

// TestTx is the book's TxTest: a transaction sees what the ones before it have
// committed, and not what they have rolled back.
func TestTx(t *testing.T) {
	tm := start(t.TempDir(), 8)
	blk := newBlocks(t, tm, 2)[1]

	tx1 := begin(t, tm)
	tx1.pin(blk)
	tx1.setInt(blk, 80, 1)
	tx1.setString(blk, 40, "one")
	tx1.wantInt(blk, 80, 1)
	tx1.wantString(blk, 40, "one")
	tx1.Commit()

	tx2 := begin(t, tm)
	tx2.pin(blk)
	tx2.wantInt(blk, 80, 1)
	tx2.wantString(blk, 40, "one")
	tx2.setInt(blk, 80, 2)
	tx2.setString(blk, 40, "one!")
	tx2.Commit()

	tx3 := begin(t, tm)
	tx3.pin(blk)
	tx3.setInt(blk, 80, 9999)
	tx3.setInt(blk, 80, 10000)
	tx3.wantInt(blk, 80, 10000)
	tx3.Rollback()

	tx4 := begin(t, tm)
	tx4.pin(blk)
	tx4.wantInt(blk, 80, 2)
	tx4.wantString(blk, 40, "one!")
	tx4.Commit()
}

// TestCrash starts a second run while a transaction of the first has not ended.
func TestCrash(t *testing.T) {
	dir := t.TempDir()
	tm := start(dir, 1)
	blks := newBlocks(t, tm, 3)
	tx1 := begin(t, tm)
	for i, blk := range blks { // with one buffer, each Pin writes the block before
		tx1.pin(blk)
		tx1.setInt(blk, 0, uint64(i)+10)
		tx1.Unpin(blk)
	}
	tx1.Commit()
	tx2 := begin(t, tm)
	for _, blk := range blks {
		tx2.pin(blk)
		tx2.setInt(blk, 0, 99)
		tx2.Unpin(blk)
	}

	tm = start(dir, 1)
	tx := begin(t, tm)
	tx.wantSize("testfile", 3)
	for i, blk := range blks {
		tx.pin(blk)
		tx.wantInt(blk, 0, uint64(i)+10)
		tx.Unpin(blk)
	}
	tx.Commit()
}

// TestAppend checks that a file keeps the blocks that a transaction has appended,
// with zeros if the transaction rolls back.
func TestAppend(t *testing.T) {
	tm := start(t.TempDir(), 2)
	tx1 := begin(t, tm)
	tx1.wantSize("testfile", 0)
	blk0 := tx1.append("testfile", 0)
	tx1.wantSize("testfile", 1)
	tx1.wantSize("another", 0)
	tx1.pin(blk0)
	tx1.wantInt(blk0, 0, 0)
	tx1.setInt(blk0, 0, 7)
	tx1.Commit()

	tx2 := begin(t, tm)
	blk1 := tx2.append("testfile", 1)
	tx2.pin(blk1)
	tx2.setInt(blk1, 4088, 8)
	tx2.Rollback()

	tx3 := begin(t, tm)
	tx3.wantSize("testfile", 2)
	tx3.pin(blk0)
	tx3.pin(blk1)
	tx3.wantInt(blk0, 0, 7)
	tx3.wantInt(blk1, 4088, 0)
	tx3.Commit()
}

// TestPins checks that a block stays in its buffer until its last Unpin, or the
// end of the transaction.
func TestPins(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		tm := start(t.TempDir(), 2)
		blks := newBlocks(t, tm, 3)
		want := func(tx testTx, want uint64) {
			t.Helper()
			if got := tx.AvailableBuffers(); got != want {
				t.Errorf("AvailableBuffers() = %d, want %d", got, want)
			}
		}
		tx1 := begin(t, tm)
		want(tx1, 2)
		tx1.pin(blks[0])
		tx1.pin(blks[0])
		want(tx1, 1)
		tx1.pin(blks[1])
		want(tx1, 0)
		if tx1.Pin(blks[2]) {
			t.Error("a third block got one of two buffers")
		}
		tx1.pin(blks[0]) // needs no buffer
		tx1.Unpin(blks[0])
		tx1.Unpin(blks[0])
		want(tx1, 0)
		tx1.wantInt(blks[0], 0, 0)
		tx1.Unpin(blks[0])
		want(tx1, 1)
		tx1.pin(blks[2])
		tx1.pin(blks[2])
		want(tx1, 0)
		tx1.Unpin(blks[1])
		want(tx1, 1)
		tx1.pin(blks[0]) // needs a buffer again
		want(tx1, 0)
		tx1.wantInt(blks[0], 0, 0)
		tx1.Commit()

		tx2 := begin(t, tm)
		want(tx2, 2)
		tx2.pin(blks[0])
		tx2.pin(blks[0])
		tx2.Rollback()
		want(begin(t, tm), 2)
	})
}

// TestIsolation checks that a transaction waits for the end of another one that
// uses the same blocks, or the length of the same file, in a conflicting way.
func TestIsolation(t *testing.T) {
	tests := []struct {
		name   string
		first  func(tx testTx, blk file.BlockId)
		second func(tx testTx, blk file.BlockId) bool // runs after Commit of the first
		waits  bool
	}{
		{"read-read", func(tx testTx, blk file.BlockId) { tx.wantInt(blk, 0, 0) },
			func(tx testTx, blk file.BlockId) bool { n, ok := tx.GetInt(blk, 0); return ok && n == 0 }, false},
		{"read-write", func(tx testTx, blk file.BlockId) { tx.wantInt(blk, 0, 0) },
			func(tx testTx, blk file.BlockId) bool { return tx.SetInt(blk, 0, 1) }, true},
		{"write-read", func(tx testTx, blk file.BlockId) { tx.setInt(blk, 0, 5) },
			func(tx testTx, blk file.BlockId) bool { n, ok := tx.GetInt(blk, 0); return ok && n == 5 }, true},
		{"write-readstring", func(tx testTx, blk file.BlockId) { tx.setString(blk, 0, "x") },
			func(tx testTx, blk file.BlockId) bool { s, ok := tx.GetString(blk, 0); return ok && s == "x" }, true},
		{"write-writestring", func(tx testTx, blk file.BlockId) { tx.setInt(blk, 0, 5) },
			func(tx testTx, blk file.BlockId) bool { return tx.SetString(blk, 0, "x") }, true},
		{"append-size", func(tx testTx, blk file.BlockId) { tx.append("testfile", 1) },
			func(tx testTx, blk file.BlockId) bool { n, ok := tx.Size("testfile"); return ok && n == 2 }, true},
		{"size-append", func(tx testTx, blk file.BlockId) { tx.wantSize("testfile", 1) },
			func(tx testTx, blk file.BlockId) bool {
				b, ok := tx.Append("testfile")
				return ok && b == file.NewBlockId("testfile", 1)
			}, true},
		{"append-other file", func(tx testTx, blk file.BlockId) { tx.append("testfile", 1) },
			func(tx testTx, blk file.BlockId) bool { n, ok := tx.Size("another"); return ok && n == 0 }, false},
		{"append-read", func(tx testTx, blk file.BlockId) { tx.append("testfile", 1) },
			func(tx testTx, blk file.BlockId) bool { n, ok := tx.GetInt(blk, 0); return ok && n == 0 }, false},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				tm := start(t.TempDir(), 4)
				blk := newBlocks(t, tm, 1)[0]
				tx1, tx2 := begin(t, tm), begin(t, tm)
				tx1.pin(blk)
				tx2.pin(blk)
				test.first(tx1, blk)
				done := make(chan bool, 1)
				go func() { done <- test.second(tx2, blk) }()
				time.Sleep(time.Second)
				select {
				case ok := <-done:
					if test.waits || !ok {
						t.Errorf("before the end of the first transaction, the second got %v", ok)
					}
					tx1.Commit()
				default:
					if !test.waits {
						t.Error("the second transaction waits")
					}
					tx1.Commit()
					if !<-done {
						t.Error("the second transaction failed after the end of the first")
					}
				}
				tx2.Commit()
			})
		})
	}
}

// TestLockTimeout checks that a transaction can roll back after it could not get
// a lock, and that the other one is not disturbed.
func TestLockTimeout(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		tm := start(t.TempDir(), 4)
		blks := newBlocks(t, tm, 2)
		tx1, tx2 := begin(t, tm), begin(t, tm)
		for _, blk := range blks {
			tx1.pin(blk)
			tx2.pin(blk)
		}
		tx1.setInt(blks[0], 0, 1)
		tx2.setInt(blks[1], 0, 2)
		if _, ok := tx2.GetInt(blks[0], 0); ok {
			t.Error("GetInt got the lock of a changed block")
		}
		if tx2.SetInt(blks[0], 0, 3) || tx2.SetString(blks[0], 0, "s") {
			t.Error("a second transaction changed a changed block")
		}
		if _, ok := tx2.GetString(blks[0], 0); ok {
			t.Error("GetString got the lock of a changed block")
		}
		tx2.Rollback()
		tx1.wantInt(blks[0], 0, 1)
		tx1.wantInt(blks[1], 0, 0)
		tx1.Commit()
	})
}

// TestTransfers moves amounts between blocks in concurrent transactions. Some of
// them roll back, and some time out in a deadlock. Each one must see the same
// total.
func TestTransfers(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		const nblocks, nthreads, nrounds, amount = 4, 6, 20, 100
		dir := t.TempDir()
		tm := start(dir, nblocks)
		blks := newBlocks(t, tm, nblocks)
		tx := begin(t, tm)
		for _, blk := range blks {
			tx.pin(blk)
			tx.setInt(blk, 8, amount)
		}
		tx.Commit()

		// transfer returns whether the transaction has ended with Commit or a
		// wanted Rollback.
		transfer := func(from file.BlockId, to file.BlockId, rollback bool) bool {
			tx := tm.NewTransaction()
			total := uint64(0)
			for _, blk := range blks {
				if !tx.Pin(blk) {
					tx.Rollback()
					return false
				}
				n, ok := tx.GetInt(blk, 8)
				if !ok {
					tx.Rollback()
					return false
				}
				total += n
			}
			if total != nblocks*amount {
				t.Errorf("a transaction sees a total of %d, want %d", total, nblocks*amount)
			}
			n, _ := tx.GetInt(from, 8)
			if !tx.SetInt(from, 8, n-1) {
				tx.Rollback()
				return false
			}
			n, _ = tx.GetInt(to, 8)
			if !tx.SetInt(to, 8, n+1) {
				tx.Rollback()
				return false
			}
			if rollback {
				tx.Rollback()
			} else {
				tx.Commit()
			}
			return true
		}
		var wg sync.WaitGroup
		for i := 0; i < nthreads; i++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for j := 0; j < nrounds; j++ {
					for k := 0; !transfer(blks[i%nblocks], blks[(i+j+1)%nblocks], j%3 == 0); k++ {
						// other transactions need a chance to finish first
						time.Sleep(time.Duration((i+1)*(k+1)) * time.Second)
					}
				}
			}()
		}
		wg.Wait()

		total := uint64(0)
		tx = begin(t, start(dir, 1))
		for _, blk := range blks {
			tx.pin(blk)
			n, _ := tx.GetInt(blk, 8)
			total += n
			tx.Unpin(blk)
		}
		tx.Commit()
		if total != nblocks*amount {
			t.Errorf("after a restart, the total is %d, want %d", total, nblocks*amount)
		}
	})
}
