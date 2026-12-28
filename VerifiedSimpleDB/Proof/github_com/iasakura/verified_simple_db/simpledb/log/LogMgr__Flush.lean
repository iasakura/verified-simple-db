/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogMgr.Flush`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__Flush
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogMgr__flush_

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId filePath isFileMgr ownPage)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.log.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_flush : github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.flush.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogMgr.Flush.spec (GF := GF) (hG := hG) := fun lm γ dir logfile lsn rs => by
  wp_start as ⟨#Hlm, #Hlsn⟩
  unfold isLogMgr
  iNamed Hlm
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  icases HR with ⟨%s, %Hwf, HR⟩
  ihave ⟨%Hpre, %saved, Hsaved, #Hsaved', HR⟩ : iprop(⌜rs <+: s.recs⌝ ∗ ∃ saved : w64,
      lm.[LogMgr, go!"lastSavedLSN"] ↦ saved ∗
      □ (⌜uint.nat lsn ≤ uint.nat saved⌝ → isDurable γ rs) ∗
      (lm.[LogMgr, go!"lastSavedLSN"] ↦ saved -∗ ownLogMgr lm γ dir logfile lp s)) $$ [HR]
  · unfold ownLogMgr
    iNamed HR
    ihave #Hlb := isLSN_records $$ Hlsn
    ihave %Hpre := mono_list_auth_lb_valid $$ Hrecs Hlb
    isplitr
    · ipureintro; exact Hpre.2
    iexists saved
    iframe Hsaved
    isplitr
    · imodintro
      iintro %Hle
      ihave %Hlen := isLSN_mono γ lsn saved rs srs Hle $$ Hlsn Hsaved_lsn
      have h : rs <+: srs := List.prefix_of_prefix_length_le Hpre.2 Hsrs Hlen
      unfold isDurable
      iapply monoListLbOwn_le rs h $$ Hsrs
    · iintro Hsaved
      iexists saved, srs
      iframe Hcurrentblk Hlatest Hsaved Hpage Hfile Hfull Hrecs Hlatest_lsn Hsaved_lsn Hsrs
      ipureintro; exact Hsrs
  wp_auto
  wp_if_destruct
  · ihave HR := HR $$ Hsaved
    wp_apply wp_flush $$ [$Hfields $HR] as ⟨HR, #Hdurable⟩
    · ipureintro; exact Hwf
    wp_apply wp_Unlock $$ [$Hlock $Hown HR]
    · inext
      iexists _
      iframe HR
      ipureintro; exact Hwf.flush
    iapply HΦ
    unfold isDurable
    iapply monoListLbOwn_le rs Hpre $$ Hdurable
  · ihave HR := HR $$ Hsaved
    wp_apply wp_Unlock $$ [$Hlock $Hown HR]
    · inext
      iexists s
      iframe HR
      ipureintro; exact Hwf
    iapply HΦ
    iapply Hsaved'
    ipureintro; word

end proof

end Perennial
