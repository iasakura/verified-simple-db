package tx

import (
	"sync"

	"github.com/goose-lang/std/std_core"

	"github.com/iasakura/verified-simple-db/simpledb/buffer"
	"github.com/iasakura/verified-simple-db/simpledb/file"
	"github.com/iasakura/verified-simple-db/simpledb/log"
	"github.com/iasakura/verified-simple-db/simpledb/tx/concurrency"
	"github.com/iasakura/verified-simple-db/simpledb/tx/recovery"
)

// A TransactionMgr starts the transactions of a database, and has what they
// share. (In the book, the lock table and the last transaction number are static
// variables, and each new Transaction gets the managers.)
type TransactionMgr struct {
	fm      *file.FileMgr
	lm      *log.LogMgr
	bm      *buffer.BufferMgr
	locktbl *concurrency.LockTable
	// mu protects lastTxnum.
	mu *sync.Mutex
	// lastTxnum is the number of the last transaction, or 0 if there was none.
	lastTxnum uint64
}

// NewTransactionMgr undoes what the transactions of the run before have left
// behind, and returns the transaction manager of the database. Nothing else may
// change the blocks of bm.
func NewTransactionMgr(fm *file.FileMgr, lm *log.LogMgr, bm *buffer.BufferMgr) *TransactionMgr {
	recovery.Recover(lm, bm)
	return &TransactionMgr{
		fm:      fm,
		lm:      lm,
		bm:      bm,
		locktbl: concurrency.NewLockTable(),
		mu:      new(sync.Mutex),
	}
}

// NewTransaction starts a transaction.
func (tm *TransactionMgr) NewTransaction() *Transaction {
	return &Transaction{
		fm:          tm.fm,
		bm:          tm.bm,
		recoveryMgr: recovery.NewRecoveryMgr(tm.nextTxnum(), tm.lm, tm.bm),
		concurMgr:   concurrency.NewConcurrencyMgr(tm.locktbl),
		buffers:     newBufferList(tm.bm),
	}
}

// nextTxnum returns a number that no transaction has had.
func (tm *TransactionMgr) nextTxnum() uint64 {
	tm.mu.Lock()
	// No program lives long enough for an overflow.
	txnum := std_core.SumAssumeNoOverflow(tm.lastTxnum, 1)
	tm.lastTxnum = txnum
	tm.mu.Unlock()
	return txnum
}
