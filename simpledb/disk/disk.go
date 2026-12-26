// Package disk is the block device SimpleDB's file manager runs on: files of
// fixed-size blocks, read and written one block at a time. It is the trusted
// boundary of the verification: goose does not translate it, and its
// functions are modelled in Lean by hand
// (VerifiedSimpleDB/TrustedCode/github_com/iasakura/verified_simple_db/simpledb/disk.lean),
// in terms of a disk extension of GooseLang (VerifiedSimpleDB/Ext/Disk).
//
// The model: a file is a list of blocks. Each operation is one atomic step that
// cannot fail, and a written block is durable when Write returns (SimpleDB
// opens its files in "rws" mode; here O_SYNC). Reading beyond the end of a file,
// and writing further than the block after its last one, are not covered. The
// implementation provides that:
//   - mu serializes the operations;
//   - files are opened with O_SYNC, so a WriteAt returns after the data is on
//     the device;
//   - a file's directory is created when the file is first used (the model
//     has no directories: a file name is just a name);
//   - an operation that fails is retried forever instead of being reported,
//     so the program never sees a failure (it may not return, which a safety
//     model allows).
//
// Trusted beyond the operating system's file API: that a block write is
// atomic with respect to crashes (no torn block). BlockSize is 4096, the page
// size, rather than the book's 400, to make that assumption plausible.
package disk

import (
	"io"
	"os"
	"path/filepath"
	"sync"
)

// BlockSize is the size of a block in bytes.
const BlockSize uint64 = 4096

// maxBlocks is the most blocks a file can have: its size in bytes is at most
// 2^63 - 1.
const maxBlocks uint64 = (1<<63 - 1) / BlockSize

var (
	mu    sync.Mutex
	files map[string]*os.File // the open files, by name; created on first use
)

// file returns the open file name, opening (and creating) it and its
// directory if needed. The caller holds mu.
func file(name string) *os.File {
	if files == nil {
		files = make(map[string]*os.File)
	}
	if f, ok := files[name]; ok {
		return f
	}
	for {
		if err := os.MkdirAll(filepath.Dir(name), 0o755); err != nil {
			continue
		}
		f, err := os.OpenFile(name, os.O_RDWR|os.O_CREATE|os.O_SYNC, 0o644)
		if err == nil {
			files[name] = f
			return f
		}
	}
}

// offset returns the offset in bytes of block blk. For a block no file can have
// it is negative, which ReadAt and WriteAt always refuse, so that the operation
// does not return; blk*BlockSize could wrap around to the offset of another
// block.
func offset(blk uint64) int64 {
	if blk >= maxBlocks {
		return -1
	}
	return int64(blk * BlockSize)
}

// Read returns the contents of block blk of the file name, a new slice of
// BlockSize bytes. The bytes beyond the end of the file read as zero.
func Read(name string, blk uint64) []byte {
	mu.Lock()
	defer mu.Unlock()
	f := file(name)
	b := make([]byte, BlockSize)
	for {
		n, err := f.ReadAt(b, offset(blk))
		if err == nil || err == io.EOF {
			clear(b[n:])
			return b
		}
	}
}

// Write replaces block blk of the file name by data, which has BlockSize
// bytes, extending the file (with zero blocks) if needed. The block is durable
// when Write returns.
func Write(name string, blk uint64, data []byte) {
	if uint64(len(data)) != BlockSize {
		panic("disk.Write: data is not one block")
	}
	mu.Lock()
	defer mu.Unlock()
	f := file(name)
	for {
		if _, err := f.WriteAt(data, offset(blk)); err == nil {
			return
		}
	}
}

// Size returns the number of blocks of the file name (0 if it does not exist
// yet, which creates it).
func Size(name string) uint64 {
	mu.Lock()
	defer mu.Unlock()
	f := file(name)
	for {
		if st, err := f.Stat(); err == nil {
			return uint64(st.Size()) / BlockSize
		}
	}
}
