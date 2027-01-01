/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.BufferMgr.Available`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Available
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Available.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Available.spec (GF := GF) (hG := hG) := fun bm γ dir logfile => by
  wp_start as #Hbm
  unfold isBufferMgr
  icases Hbm with ⟨%mu, %cond, %bufs, %maxWait, %γm, %fm, Hbm⟩
  iNamed Hbm
  wp_auto
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  unfold ownBufferMgr
  iNamed HR
  wp_auto
  wp_apply wp_Unlock $$ [$Hlock $Hown Hbufs Havail Hblocks Hflushed Hpinned]
  · inext
    iexists σ
    iframe Hbufs Havail Hblocks Hflushed Hpinned
    ipureintro; exact ⟨Hwf, Hptrs⟩
  iapply HΦ
  itrivial

end proof

end Perennial
