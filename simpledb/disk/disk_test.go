package disk

import (
	"bytes"
	"testing"
)

func TestReadWriteSize(t *testing.T) {
	name := t.TempDir() + "/sub/dir/f" // the directories are created
	if got := Size(name); got != 0 {
		t.Fatalf("Size of a new file = %d, want 0", got)
	}
	data := bytes.Repeat([]byte{0xab}, int(BlockSize))
	Write(name, 2, data)
	if got := Size(name); got != 3 {
		t.Errorf("Size = %d, want 3", got)
	}
	if got := Read(name, 2); !bytes.Equal(got, data) {
		t.Errorf("Read(2) is not what was written")
	}
	zero := make([]byte, BlockSize)
	if got := Read(name, 0); !bytes.Equal(got, zero) {
		t.Errorf("Read(0) of a hole is not zero")
	}
	if got := Read(name, 5); !bytes.Equal(got, zero) {
		t.Errorf("Read(5) past the end is not zero")
	}
}

func TestWriteNotOneBlockPanics(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Errorf("Write of a short slice did not panic")
		}
	}()
	Write(t.TempDir()+"/f", 0, []byte{1})
}

func TestOffset(t *testing.T) {
	for _, c := range []struct {
		blk  uint64
		want int64
	}{
		{0, 0},
		{3, 3 * int64(BlockSize)},
		{maxBlocks - 1, 1<<63 - 1 - 8191},
		{maxBlocks, -1},
		{1 << 52, -1}, // blk*BlockSize wraps around to 0
		{1<<64 - 1, -1},
	} {
		if got := offset(c.blk); got != c.want {
			t.Errorf("offset(%d) = %d, want %d", c.blk, got, c.want)
		}
	}
}
