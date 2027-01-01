/-
The results of the proofs of `github.com/iasakura/verified-simple-db/simpledb/tx/recovery`: every
`<F>.wp_proof` of
`VerifiedSimpleDB/Proof/github_com/iasakura/verified_simple_db/simpledb/tx/recovery/` applied to
its callees' results, in dependency order.

Written by hand, like the `Link` of `simpledb/file` (see there).
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.file.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.log.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.buffer.Link
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__Commit
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__Rollback
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__SetInt
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__SetString
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__logUpdate
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr__undoUpdates
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendCheckpoint : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendCheckpoint.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetRange
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Append

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendTxRecord : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendTxRecord.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetRange
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Append

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendUpdate : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.appendUpdate.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.wp_MaxLength
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPage
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetInt
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetString
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_SetBytes
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetRange
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Append

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_readLogRecord : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.readLogRecord.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewPageFromBytes
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetInt
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetString
    github_com.iasakura.verified_simple_db.simpledb.file.wp_MaxLength
    github_com.iasakura.verified_simple_db.simpledb.file.wp_NewBlockId
    github_com.iasakura.verified_simple_db.simpledb.file.Page.wp_GetBytes

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_NewRecoveryMgr : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.NewRecoveryMgr.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendTxRecord

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_logUpdate : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.logUpdate.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.logUpdate.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_GetRange
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendUpdate

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_SetInt : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetInt.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetInt.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_logUpdate
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_SetInt

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_SetString : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetString.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.SetString.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.file.wp_MaxLength
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_logUpdate
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_SetString

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_Commit : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Commit.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Commit.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_FlushAll
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendTxRecord
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Flush

end link

/-! `BufferMgr.Pin` uses the package `time`, whose specs need the clock and `HasLC.hasLC`. So `undo`
and its callers need them, too. -/

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_undo : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.undo.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Pin
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.wp_SetRange
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_Unpin

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_undoUpdates : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.undoUpdates.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.undoUpdates.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Iterator
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_HasNext
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_Next
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_readLogRecord
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_undo

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_Rollback : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Rollback.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.Rollback.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.RecoveryMgr.wp_undoUpdates
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_FlushAll
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendTxRecord
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Flush

theorem github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_Recover : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover.spec (GF := GF) (hG := hG) :=
  github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover.wp_proof
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Iterator
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_HasNext
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.wp_Next
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_readLogRecord
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_undo
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.wp_FlushAll
    github_com.iasakura.verified_simple_db.simpledb.tx.recovery.wp_appendCheckpoint
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.wp_Flush

end link

end Perennial
