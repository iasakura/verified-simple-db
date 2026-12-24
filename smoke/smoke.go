// Package smoke is a minimal package that checks the goose → Lean pipeline of
// this repository (translation, generated proofs and a hand-written proof).
package smoke

// Max returns the larger of a and b.
func Max(a, b uint64) uint64 {
	if a < b {
		return b
	}
	return a
}

// Swap exchanges the values that p and q point to.
func Swap(p, q *uint64) {
	t := *p
	*p = *q
	*q = t
}
