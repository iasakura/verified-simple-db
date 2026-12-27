/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Append`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Append
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__path
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.disk.Size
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

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_path : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec (GF := GF) (hG := hG))
    (wp_diskSize : github_com.iasakura.verified_simple_db.simpledb.disk.Size.spec (GF := GF) (hG := hG))
    (wp_diskWrite : github_com.iasakura.verified_simple_db.simpledb.disk.Write.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.spec (GF := GF) (hG := hG) := by
  intro fm dir filename
  iintro %Φ ⟨#Hpkg, #Hfm⟩ HAU
  icases isFileMgr_open $$ Hfm with ⟨%γ, %mu, #Hmu, #Hdir, #Hlock⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  wp_apply wp_path $$ [$Hfm]
  unfold fileMgrInv
  icases HR with ⟨%d, HR⟩
  icases (diskFiles_take _ _ d _ _ (inDir_filePath dir filename)).1 $$ HR with ⟨Hlf, HR⟩
  -- the length, from the half that the mutex protects
  wp_apply wp_diskSize
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _, _
  iframe Hlf
  iintro %n ⟨%Hn, Hlf⟩
  imod Hmask
  imodintro
  iintro -
  wp_auto
  wp_apply wp_slice_make2 (V := w8) (W64 4096) as %sl ⟨Hsl, -⟩
  · ipureintro; decide
  -- the write, from both halves: the length is still `n`
  wp_apply wp_diskWrite $$ [$Hsl]
  · ipureintro; exact List.length_replicate
  have ez : List.replicate 4096 (_root_.Perennial.zero_val w8) = zeroBlock := rfl
  imod HAU with ⟨%bs, Hf, Hclose⟩
  ihave %Heq := diskPointsto_agree $$ Hlf Hf
  subst Heq
  imodintro
  iexists d (filePath dir filename)
  isplitl [Hlf Hf]
  · isplitl
    · iapply (diskPointsto_halves _ _ _).2; iframe
    · ipureintro; omega
  rw [Hn.1, writeBlock_append]
  try rw [ez]
  iintro Hf
  icases (diskPointsto_halves _ _ _).1 $$ Hf with ⟨Hlf, Hf⟩
  imod Hclose $$ %n [$Hf] with HΦ
  · ipureintro; exact Hn
  imodintro
  iintro Hsl
  wp_auto
  wp_apply wp_Unlock $$ [$Hlock $Hown HR Hlf]
  · inext
    iexists _
    iapply diskFiles_put _ _ d _ _ _ (inDir_filePath dir filename)
    iframe
  iapply HΦ
  itrivial

end proof

end Perennial
