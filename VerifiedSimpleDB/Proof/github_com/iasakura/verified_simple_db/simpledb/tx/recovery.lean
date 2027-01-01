/-
The proofs of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery`: the shared definitions
(`LogRecord`, `RecoveryState`, `Encoding`, `RecoveryMgrBase`), the steps of the ghost state
(`RecoverySteps`, `RecoveryEnd`, `RecoverLoop`), what a crash leaves (`Crash`), and the linked results
(`Link`), `github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_<F>` for each function `F`.
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.LogRecord
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryState
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Encoding
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgrBase
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverySteps
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryEnd
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoverLoop
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Crash
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Link

@[expose] public section
