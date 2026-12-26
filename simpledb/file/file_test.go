package file

import (
	"bytes"
	"sync"
	"testing"
)

// TestFileMgr is the book's FileTest (Fig. 3.12).
func TestFileMgr(t *testing.T) {
	fm := NewFileMgr(t.TempDir() + "/filetest")
	blk := NewBlockId("testfile", 2)
	p1 := NewPage(fm.BlockSize())
	pos1 := uint64(88)
	p1.SetString(pos1, "abcdefghijklm")
	size := MaxLength(uint64(len("abcdefghijklm")))
	pos2 := pos1 + size
	p1.SetInt(pos2, 345)
	fm.Write(blk, p1)

	p2 := NewPage(fm.BlockSize())
	fm.Read(blk, p2)
	if got := p2.GetInt(pos2); got != 345 {
		t.Errorf("offset %d contains %d, want 345", pos2, got)
	}
	if got := p2.GetString(pos1); got != "abcdefghijklm" {
		t.Errorf("offset %d contains %q, want %q", pos1, got, "abcdefghijklm")
	}
	if got := fm.Length("testfile"); got != 3 {
		t.Errorf("Length = %d, want 3", got)
	}
}

func TestAppend(t *testing.T) {
	fm := NewFileMgr(t.TempDir())
	for i := uint64(0); i < 3; i++ {
		if blk := fm.Append("f"); blk != NewBlockId("f", i) {
			t.Fatalf("Append = %v, want block %d", blk, i)
		}
	}
	if got := fm.Length("f"); got != 3 {
		t.Errorf("Length = %d, want 3", got)
	}
	p := NewPage(fm.BlockSize())
	p.SetInt(0, 7)
	fm.Read(NewBlockId("f", 1), p)
	if !bytes.Equal(p.contents(), make([]byte, fm.BlockSize())) {
		t.Errorf("an appended block is not zero")
	}
}

// TestReopen reads, through a new FileMgr, what another one wrote.
func TestReopen(t *testing.T) {
	dir := t.TempDir()
	fm1 := NewFileMgr(dir)
	blk := fm1.Append("f")
	p := NewPage(fm1.BlockSize())
	p.SetString(0, "durable")
	fm1.Write(blk, p)

	fm2 := NewFileMgr(dir)
	q := NewPage(fm2.BlockSize())
	fm2.Read(blk, q)
	if got := q.GetString(0); got != "durable" {
		t.Errorf("GetString = %q, want %q", got, "durable")
	}
}

// TestConcurrentAppend checks that concurrent Appends get distinct blocks.
func TestConcurrentAppend(t *testing.T) {
	fm := NewFileMgr(t.TempDir())
	const threads, per = 8, 10
	var mu sync.Mutex
	seen := make(map[uint64]bool)
	var wg sync.WaitGroup
	for i := 0; i < threads; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < per; j++ {
				blk := fm.Append("f")
				mu.Lock()
				if seen[blk.Number] {
					t.Errorf("block %d appended twice", blk.Number)
				}
				seen[blk.Number] = true
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	if got := fm.Length("f"); got != threads*per {
		t.Errorf("Length = %d, want %d", got, threads*per)
	}
}

func TestPageBytes(t *testing.T) {
	p := NewPage(64)
	p.SetBytes(10, []byte{1, 2, 3})
	b := p.GetBytes(10)
	if !bytes.Equal(b, []byte{1, 2, 3}) {
		t.Fatalf("GetBytes = %v, want [1 2 3]", b)
	}
	b[0] = 9 // GetBytes returns a copy
	if got := p.GetBytes(10); got[0] != 1 {
		t.Errorf("modifying GetBytes' result changed the page")
	}
	if got := p.GetInt(10); got != 3 {
		t.Errorf("length prefix = %d, want 3", got)
	}
}

func TestPageOverflowPanics(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Errorf("SetBytes past the end of the page did not panic")
		}
	}()
	p := NewPage(16)
	p.SetBytes(4, []byte{1, 2, 3, 4, 5}) // 4 + 8 + 5 > 16
}

func TestGetBytesBadLengthPanics(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Errorf("GetBytes of a length past the end of the page did not panic")
		}
	}()
	p := NewPage(16)
	p.SetInt(0, ^uint64(0)) // a corrupt length
	p.GetBytes(0)
}
