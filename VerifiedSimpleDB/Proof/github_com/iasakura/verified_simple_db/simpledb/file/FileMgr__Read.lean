/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/file.FileMgr.Read`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Read
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__path
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__contents
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.disk.Read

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

theorem github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_path : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.path.spec (GF := GF) (hG := hG))
    (wp_contents : github_com.iasakura.verified_simple_db.simpledb.file.Page.contents.spec (GF := GF) (hG := hG))
    (wp_diskRead : github_com.iasakura.verified_simple_db.simpledb.disk.Read.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.spec (GF := GF) (hG := hG) := by
  intro fm dir blk p old
  iintro %Φ ⟨#Hpkg, #Hfm, Hp, %Hold⟩ HAU
  icases isFileMgr_open $$ Hfm with ⟨%γ, %mu, #Hmu, #Hdir, #Hlock⟩
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_Lock $$ [$Hlock] as ⟨Hown, HR⟩
  iStructNamed blk
  wp_apply wp_path $$ [$Hfm]
  wp_apply wp_diskRead
  imod HAU with ⟨%q, %bs, %b, ⟨Hf, %Hb⟩, Hclose⟩
  imodintro
  iexists q, bs, b
  iframe Hf
  isplitr
  · ipureintro; exact Hb
  iintro ⟨%Hlen, Hf⟩
  imod Hclose $$ Hf with HΦ
  imodintro
  iintro %sl Hsl
  wp_auto
  unfold ownPage
  iNamed Hp
  wp_apply wp_contents $$ [$Hbuf] as Hbuf
  wp_apply wp_slice_copy $$ [$Hs $Hsl] as %n ⟨-, Hs, -⟩
  wp_apply wp_Unlock $$ [$Hlock $Hown $HR]
  iapply HΦ
  isplitl [Hbuf Hs]
  · iexists s
    iframe Hbuf
    have e : b.take old.length ++ old.drop b.length = b := by
      rw [Hold, Hlen, List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
        List.append_nil]
    rw [e]
    iexact Hs
  · ipureintro; exact Hlen

end proof

end Perennial
