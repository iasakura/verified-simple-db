/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.Buffer.GetString`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer__GetString
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetString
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

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetString.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_GetString : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetString.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.Buffer.GetString.spec (GF := GF) (hG := hG) := by
  intro b γ blk off
  iintro %Φ ⟨#Hpkg, Hpin⟩ HAU
  unfold ownPin
  iNamed Hpin
  wp_method_call
  wp_call
  wp_auto
  unfold isBufferLock
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%σ, %Hwf, HR⟩
  ihave %Hb := ownBufferMgr_pin $$ HR Hpin
  obtain ⟨i, s, hi, rfl, hblk, -⟩ := Hb
  obtain ⟨h, hh, Hs⟩ := Hwf.holds _ _ _ hi hblk
  obtain ⟨vs, v, rfl, hpage, -⟩ := Hs.page
  icases ownBufferMgr_open hi $$ HR with ⟨-, Hb, Havail, Hblocks, Hflushed, Hpinned, HR⟩
  icases (ownBuffer_open _ _ _ _).1 $$ Hb with ⟨%p, %blk1, #Hfields, %Hblkeq, #Hlog, Hassigned, Hblk,
    Hpins, Htxnum, Hlsn, Hpage, Hunpinned⟩
  icases isBuffer_open _ _ _ _ _ $$ Hfields with ⟨%fm, %lm, #fm, #lm, #contents, -⟩

  -- the read. The string is known to be in the block before the page is read.
  iapply fupd_wp
  rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
  imod HAU with ⟨%q, %vs', %v', ⟨Hblock, %Hoff⟩, HcloseAU⟩
  unfold ownBlock
  ihave %Hlk := ghost_map_lookup $$ Hblocks Hblock
  obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp (Option.some.inj (hh.symm.trans Hlk))
  imod HcloseAU $$ Hblock with HΦ
  imodintro
  wp_auto
  wp_apply wp_GetString p s.page off (by rw [Hwf.page_length _ _ hi, hpage]; word) $$ [$Hpage]
    as Hpage

  ihave HR := HR $$ %σ %s %_ %_ %_ [] [Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned] Havail
    Hblocks Hflushed Hpinned
  · ipureintro; exact ⟨(set_self hi).symm, rfl, rfl, rfl, rfl⟩
  · iapply (ownBuffer_open _ _ _ _).2
    iexists p, blk1
    iframe Hfields Hlog Hassigned Hblk Hpins Htxnum Hlsn Hpage Hunpinned
    ipureintro; exact Hblkeq
  wp_apply wp_Unlock $$ [$Hlock $Hown HR]
  · inext
    iexists σ
    iframe HR
    ipureintro; exact Hwf

  rw [hpage]
  iapply HΦ
  iexists bm, dir, logfile, mu, bufs, γm
  iframe Hpin
  iframe #

end proof

end Perennial
