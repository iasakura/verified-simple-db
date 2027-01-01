package file

import "encoding/binary"

// IntSize is the size of an integer in a page. The book stores Java ints
// (Integer.BYTES = 4); this port stores uint64s, big-endian like Java's
// ByteBuffer.
const IntSize uint64 = 8

// A Page holds the contents of a block (or of a log record) in memory, and
// reads and writes integers, byte slices and strings at given offsets.
//
// An offset or a length that does not fit in the page panics (where the
// book's ByteBuffer throws).
type Page struct {
	buf []byte
}

// NewPage returns a zeroed page of size bytes (the book's Page(int
// blocksize), for data buffers).
func NewPage(size uint64) *Page {
	return &Page{buf: make([]byte, size)}
}

// NewPageFromBytes returns a page backed by b (the book's Page(byte[] b), for
// log pages).
func NewPageFromBytes(b []byte) *Page {
	return &Page{buf: b}
}

// GetInt returns the integer at offset.
func (p *Page) GetInt(offset uint64) uint64 {
	return binary.BigEndian.Uint64(p.buf[offset : offset+IntSize])
}

// SetInt writes the integer n at offset.
func (p *Page) SetInt(offset uint64, n uint64) {
	binary.BigEndian.PutUint64(p.buf[offset:offset+IntSize], n)
}

// GetBytes returns a copy of the byte slice at offset: its length, then its
// bytes. The bytes are sliced before the copy is allocated, so that a length
// that does not fit in the page panics there (an overflowing
// offset+IntSize+length is below offset+IntSize and panics too) rather than
// allocating it.
func (p *Page) GetBytes(offset uint64) []byte {
	length := p.GetInt(offset)
	src := p.buf[offset+IntSize : offset+IntSize+length]
	b := make([]byte, length)
	copy(b, src)
	return b
}

// SetBytes writes the byte slice b at offset: its length, then its bytes.
func (p *Page) SetBytes(offset uint64, b []byte) {
	length := uint64(len(b))
	p.SetInt(offset, length)
	copy(p.buf[offset+IntSize:offset+IntSize+length], b)
}

// GetString returns the string at offset, stored as its bytes.
func (p *Page) GetString(offset uint64) string {
	return string(p.GetBytes(offset))
}

// SetString writes the string s at offset, as its bytes.
func (p *Page) SetString(offset uint64, s string) {
	p.SetBytes(offset, []byte(s))
}

// GetRange returns a copy of the length bytes at offset, whatever they mean.
// (Not in the book; the recovery manager saves with it what a change overwrites.)
func (p *Page) GetRange(offset uint64, length uint64) []byte {
	src := p.buf[offset : offset+length]
	b := make([]byte, length)
	copy(b, src)
	return b
}

// SetRange writes the bytes b at offset, without their length.
func (p *Page) SetRange(offset uint64, b []byte) {
	copy(p.buf[offset:offset+uint64(len(b))], b)
}

// MaxLength returns the space a string of strlen bytes takes in a page. (The
// book counts characters, at most bytesPerChar bytes each in its charset,
// US-ASCII; a Go string's length is its number of bytes.)
func MaxLength(strlen uint64) uint64 {
	return IntSize + strlen
}

// contents returns the page's bytes, for FileMgr.
func (p *Page) contents() []byte {
	return p.buf
}
