/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Write`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Write
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__path
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__contents
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.disk.Write

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.file.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_path : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec (GF := GF) (hG := hG))
    (wp_contents : github_com.iasakura.verified_simple_db.simpledb.file.Page.contents.spec (GF := GF) (hG := hG))
    (wp_diskWrite : github_com.iasakura.verified_simple_db.simpledb.disk.Write.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Write.spec (GF := GF) (hG := hG) := by
  intro fm dir blk p b
  iintro %Φ ⟨#Hpkg, #Hfm, Hp, %Hb⟩ HAU
  icases isFileMgr_open $$ Hfm with ⟨%γ, %mu, #Hmu, #Hdir, #Hlock⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  iStructNamed blk
  wp_apply wp_path $$ [$Hfm]
  unfold ownPage
  iNamed Hp
  wp_apply wp_contents $$ [$Hbuf] as Hbuf
  wp_apply wp_diskWrite $$ [$Hs]
  · ipureintro; exact Hb
  unfold fileMgrInv
  icases HR with ⟨%d, HR⟩
  icases (diskFiles_take _ _ d _ _ (inDir_filePath dir blk.Filename')).1 $$ HR with ⟨Hlf, HR⟩
  imod HAU with ⟨%bs, ⟨Hf, %Hle⟩, Hclose⟩
  ihave %Heq := diskPointsto_agree $$ Hlf Hf
  subst Heq
  imodintro
  iexists d (filePath dir blk.Filename')
  isplitl [Hlf Hf]
  · isplitl
    · iapply (diskPointsto_halves _ _ _).2; iframe
    · ipureintro; exact Hle
  iintro Hf
  icases (diskPointsto_halves _ _ _).1 $$ Hf with ⟨Hlf, Hf⟩
  imod Hclose $$ Hf with HΦ
  imodintro
  iintro Hs
  wp_auto
  wp_apply wp_Unlock $$ [$Hlock $Hown HR Hlf]
  · inext
    iexists _
    iapply diskFiles_put _ _ d _ _ _ (inDir_filePath dir blk.Filename')
    iframe
  iapply HΦ
  iexists s
  iframe

end proof

end Perennial
