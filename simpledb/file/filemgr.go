package file

import (
	"sync"

	"github.com/iasakura/verified-simple-db/simpledb/disk"
)

// A FileMgr reads and writes the blocks of the files of a database directory,
// on the block device of package disk.
//
// The book's FileMgr also records whether the database is new and deletes
// leftover temporary tables. Here isNew is dropped (recovery runs at every
// start, which on an empty log does nothing), temporary tables come with
// chapter 13, and the directory is created by package disk.
type FileMgr struct {
	// mu serializes Read, Write and Append, as the book's synchronized. Only
	// Append needs it: disk's operations are atomic, and Append is two of
	// them (Size, then Write), which must not interleave with another
	// Append.
	mu  *sync.Mutex
	dir string
}

// NewFileMgr returns the file manager of the database directory dir.
func NewFileMgr(dir string) *FileMgr {
	return &FileMgr{mu: new(sync.Mutex), dir: dir}
}

// path returns the name, for disk, of the file filename of the database.
func (fm *FileMgr) path(filename string) string {
	return fm.dir + "/" + filename
}

// Read reads block blk into the page p.
func (fm *FileMgr) Read(blk BlockId, p *Page) {
	fm.mu.Lock()
	b := disk.Read(fm.path(blk.Filename), blk.Number)
	copy(p.contents(), b)
	fm.mu.Unlock()
}

// Write writes the page p, of BlockSize bytes, to block blk.
func (fm *FileMgr) Write(blk BlockId, p *Page) {
	fm.mu.Lock()
	disk.Write(fm.path(blk.Filename), blk.Number, p.contents())
	fm.mu.Unlock()
}

// Append adds a zeroed block at the end of the file filename and returns it.
func (fm *FileMgr) Append(filename string) BlockId {
	fm.mu.Lock()
	path := fm.path(filename)
	newblknum := disk.Size(path)
	blk := BlockId{Filename: filename, Number: newblknum}
	disk.Write(path, newblknum, make([]byte, disk.BlockSize))
	fm.mu.Unlock()
	return blk
}

// Length returns the number of blocks of the file filename.
func (fm *FileMgr) Length(filename string) uint64 {
	return disk.Size(fm.path(filename))
}

// BlockSize returns the size of a block.
func (fm *FileMgr) BlockSize() uint64 {
	return disk.BlockSize
}
