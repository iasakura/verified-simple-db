package concurrency

import (
	"math/rand"
	"runtime"
	"sync"
	"testing"
	"time"

	"github.com/iasakura/verified-simple-db/simpledb/file"
)

func block(n uint64) file.BlockId { return file.NewBlockId("testfile", n) }

// newTestTable returns a lock table whose SLock and XLock wait for wait.
func newTestTable(wait time.Duration) *LockTable {
	lt := NewLockTable()
	lt.maxWait = wait
	return lt
}

// try fails the test unless a lock was given (ok) as wanted.
func try(t *testing.T, what string, ok bool, want bool) {
	t.Helper()
	if ok != want {
		t.Fatalf("%s = %v, want %v", what, ok, want)
	}
}

// nlocks fails the test unless the lock table has want for blk.
func nlocks(t *testing.T, lt *LockTable, blk file.BlockId, want int64) {
	t.Helper()
	lt.mu.Lock()
	got := lt.locks[blk]
	lt.mu.Unlock()
	if got != want {
		t.Errorf("the lock table has %d for %v, want %d", got, blk, want)
	}
}

// TestCompatible checks which locks two transactions can have on one block.
func TestCompatible(t *testing.T) {
	lt := newTestTable(time.Millisecond)
	a, b := NewConcurrencyMgr(lt), NewConcurrencyMgr(lt)

	try(t, "a.SLock(1)", a.SLock(block(1)), true)
	try(t, "b.SLock(1)", b.SLock(block(1)), true)
	nlocks(t, lt, block(1), 2)
	try(t, "a.XLock(1) with b's slock", a.XLock(block(1)), false)
	nlocks(t, lt, block(1), 2)

	try(t, "a.XLock(2)", a.XLock(block(2)), true)
	nlocks(t, lt, block(2), -1)
	try(t, "b.SLock(2) with a's xlock", b.SLock(block(2)), false)
	try(t, "b.XLock(2) with a's xlock", b.XLock(block(2)), false)

	b.Release()
	nlocks(t, lt, block(1), 1)
	nlocks(t, lt, block(2), -1)
	try(t, "a.XLock(1) after b.Release()", a.XLock(block(1)), true)
	a.Release()
	try(t, "b.XLock(1) after a.Release()", b.XLock(block(1)), true)
	try(t, "b.XLock(2) after a.Release()", b.XLock(block(2)), true)
	b.Release()
	if len(lt.locks) != 0 {
		t.Errorf("the lock table has %v after all releases", lt.locks)
	}
}

// TestAgain checks that a transaction asks the lock table for a lock only once.
func TestAgain(t *testing.T) {
	lt := newTestTable(time.Millisecond)
	a := NewConcurrencyMgr(lt)
	for i := 0; i < 3; i++ {
		try(t, "a.SLock(1)", a.SLock(block(1)), true)
		nlocks(t, lt, block(1), 1)
	}
	for i := 0; i < 3; i++ {
		try(t, "a.XLock(1)", a.XLock(block(1)), true)
		try(t, "a.SLock(1) with its own xlock", a.SLock(block(1)), true)
		nlocks(t, lt, block(1), -1)
	}
	a.Release()
	nlocks(t, lt, block(1), 0)
	a.Release()
	try(t, "a.SLock(1) after a.Release()", a.SLock(block(1)), true)
	nlocks(t, lt, block(1), 1)
}

// waitFor returns what done receives.
func waitFor(t *testing.T, done chan bool) bool {
	t.Helper()
	select {
	case ok := <-done:
		return ok
	case <-time.After(20 * time.Second):
		t.Fatal("still waiting for the lock")
		return false
	}
}

// TestWake checks that a release wakes a transaction that waits. The time limit
// is so long that the test fails if only the timer wakes it.
func TestWake(t *testing.T) {
	lt := newTestTable(time.Hour)
	a, b := NewConcurrencyMgr(lt), NewConcurrencyMgr(lt)
	done := make(chan bool)

	try(t, "a.XLock(1)", a.XLock(block(1)), true)
	go func() { done <- b.SLock(block(1)) }()
	time.Sleep(10 * time.Millisecond)
	a.Release()
	try(t, "b.SLock(1)", waitFor(t, done), true)

	// The book's unlock does not wake b here: one slock is left, b's own.
	try(t, "a.SLock(1)", a.SLock(block(1)), true)
	go func() { done <- b.XLock(block(1)) }()
	time.Sleep(10 * time.Millisecond)
	a.Release()
	try(t, "b.XLock(1)", waitFor(t, done), true)
	nlocks(t, lt, block(1), -1)
}

// TestDeadlock lets two transactions that have slocks on a block both ask for
// the xlock. At least one of them must give up; when it releases its locks, the
// other one can go on.
func TestDeadlock(t *testing.T) {
	lt := newTestTable(20 * time.Millisecond)
	var wg sync.WaitGroup
	var ready sync.WaitGroup
	ready.Add(2)
	got := make([]bool, 2)
	for i := range got {
		wg.Add(1)
		go func() {
			defer wg.Done()
			cm := NewConcurrencyMgr(lt)
			ok := cm.SLock(block(1))
			ready.Done()
			ready.Wait()
			got[i] = ok && cm.XLock(block(1))
			cm.Release()
		}()
	}
	wg.Wait()
	if got[0] && got[1] {
		t.Error("both transactions had the xlock although both had an slock")
	}
	nlocks(t, lt, block(1), 0)
}

// TestExclusion runs transactions that change two blocks, and transactions that
// read them. The race detector finds two threads that access a block at the
// same time, if one of them changes it.
func TestExclusion(t *testing.T) {
	lt := newTestTable(time.Millisecond)
	var data [2]int
	const writers, readers, rounds = 3, 2, 100
	var wg sync.WaitGroup
	// run runs a transaction until it gets its locks. Two transactions that
	// both have an slock on a block and ask for the xlock wait for each other,
	// so some of them give up. They try again after a random time.
	run := func(tx func(cm *ConcurrencyMgr) bool) {
		defer wg.Done()
		for r := 0; r < rounds; r++ {
			for ok := false; !ok; {
				cm := NewConcurrencyMgr(lt)
				ok = tx(cm)
				cm.Release()
				if !ok {
					time.Sleep(time.Duration(rand.Intn(2000)) * time.Microsecond)
				}
			}
		}
	}
	wg.Add(writers + readers)
	for i := 0; i < writers; i++ {
		go run(func(cm *ConcurrencyMgr) bool {
			if !cm.XLock(block(0)) || !cm.XLock(block(1)) {
				return false
			}
			data[0]++
			runtime.Gosched() // let the others see data[0] != data[1], if they can
			data[1]++
			return true
		})
	}
	for i := 0; i < readers; i++ {
		go run(func(cm *ConcurrencyMgr) bool {
			if !cm.SLock(block(1)) || !cm.SLock(block(0)) {
				return false
			}
			if data[0] != data[1] {
				t.Errorf("a transaction sees %v", data)
			}
			return true
		})
	}
	wg.Wait()
	if want := writers * rounds; data[0] != want || data[1] != want {
		t.Errorf("the blocks hold %v, want %d each", data, want)
	}
	if len(lt.locks) != 0 {
		t.Errorf("the lock table has %v after all releases", lt.locks)
	}
}
