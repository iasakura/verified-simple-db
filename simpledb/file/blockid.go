// Package file is SimpleDB's file manager (Sciore, ch. 3, simpledb.file):
// BlockId, Page and FileMgr, on top of the block device of package disk.
package file

// BlockId identifies a block: block Number of the file Filename. (The book's
// equals is ==; its toString and hashCode are not needed.)
type BlockId struct {
	Filename string
	Number   uint64
}

// NewBlockId returns the identifier of block number of the file filename.
func NewBlockId(filename string, number uint64) BlockId {
	return BlockId{Filename: filename, Number: number}
}
