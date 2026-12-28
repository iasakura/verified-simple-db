/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.NewLogMgr`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewPage
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Length
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Append
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__Read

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

theorem github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr.wp_proof
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_NewPage : github_com.iasakura.verified_simple_db.simpledb.file.NewPage.spec (GF := GF) (hG := hG))
    (wp_Length : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Length.spec (GF := GF) (hG := hG))
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Append.spec (GF := GF) (hG := hG))
    (wp_NewBlockId : github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.spec (GF := GF) (hG := hG))
    (wp_Read : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.Read.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.NewLogMgr.spec (GF := GF) (hG := hG) := fun fm dir logfile bs recs Hlog => by
  wp_start as ⟨#HisFm, Hfile⟩
  iapply wp_fupd
  wp_auto
  wp_apply wp_BlockSize
  wp_apply wp_NewPage (W64 diskBlockSize) (by decide) as %lp Hpage
  wp_apply wp_Length $$ [$HisFm]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists _, _
  iframe Hfile
  iintro %n ⟨%Hn, Hfile⟩
  imod Hmask
  imodintro
  iintro -
  wp_auto
  -- the last block, new or read from disk
  wp_join iprop(∃ (fb : List (List w8)) (cb : List w8) (full : List (List (List w8)))
      (cur : List (List w8)),
    "Hfile" ∷ filePath dir logfile d↦{½} (fb ++ [cb]) ∗
    "Hpage" ∷ ownPage lp cb ∗
    "currentblk" ∷ currentblk_ptr ↦
      ({ Filename' := logfile, Number' := W64 fb.length } : BlockId) ∗
    "logfile" ∷ logfile_ptr ↦ logfile ∗ "fm" ∷ fm_ptr ↦ fm ∗ "logpage" ∷ logpage_ptr ↦ lp ∗
    "%H" ∷ ⌜recs = full.flatten ++ cur ∧ FullBlocks fb full ∧ LogPage cb cur ∧
      fb.length < 2 ^ 51⌝) with [Hfile Hpage currentblk logfile fm logpage logsize] as H
  · have hbs : bs = [] := List.length_eq_zero_iff.mp (by have := Hn.1; word)
    subst hbs
    wp_apply wp_Append $$ [$HisFm]
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _
    iframe Hfile
    iintro %n ⟨%Hn', Hfile⟩
    imod Hmask
    imodintro
    iintro -
    wp_auto
    obtain rfl : n = W64 0 := by have := Hn'.1; simp only [List.length_nil] at this; word
    isplitr
    · ipureintro; rfl
    rw [show List.replicate (uint.nat (W64 diskBlockSize)) (W8 0) = file.zeroBlock by
      rw [show uint.nat (W64 diskBlockSize) = 4096 by decide]; rfl]
    iexists [], file.zeroBlock, [], []
    iframe Hfile Hpage currentblk logfile fm logpage
    ipureintro
    have hr : recs = [] := by
      rcases Hlog with ⟨-, h⟩ | ⟨fb, cb, _, _, h, -⟩
      · exact h
      · simp at h
    exact ⟨hr, .nil, .zero, by decide⟩
  · rcases Hlog with ⟨rfl, -⟩ | ⟨fb, cb, full, cur, rfl, rfl, Hfull, Hcb⟩
    · exact absurd (show n = W64 0 by have := Hn.1; simp only [List.length_nil] at this; word) Hif
    obtain ⟨Hn, Hmax⟩ := Hn
    simp only [List.length_append, List.length_cons, List.length_nil] at Hn Hmax
    unfold diskMaxBlocks at Hmax
    have hn1 : n - W64 1 = W64 (fb.length : Int) := by word
    have hn : uint.nat (W64 (fb.length : Int)) = fb.length := by word
    rw [hn1]
    wp_apply wp_NewBlockId
    wp_apply wp_Read $$ [$HisFm $Hpage]
    · ipureintro; exact List.length_replicate
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _, _, cb
    isplitl [Hfile]
    · iframe Hfile
      ipureintro
      show (fb ++ [cb])[uint.nat (W64 (fb.length : Int))]? = some cb
      rw [hn]; simp
    iintro Hfile
    imod Hmask
    imodintro
    iintro ⟨Hpage, -⟩
    wp_auto
    isplitr
    · ipureintro; rfl
    iexists fb, cb, full, cur
    iframe Hfile Hpage currentblk logfile fm logpage
    ipureintro
    exact ⟨rfl, Hfull, Hcb, by omega⟩
  clear Hlog
  iNamed H
  obtain ⟨rfl, Hfull, Hcb, Hsize⟩ := H
  wp_auto
  -- the ghost state
  imod mono_list_own_alloc (full.flatten ++ cur) with ⟨%γrecs, Hrecs, #Hlb⟩
  imod mono_list_own_alloc (full.flatten ++ cur) with ⟨%γdurable, Hdurable, #Hdlb⟩
  imod mono_list_own_alloc full with ⟨%γfull, Hfull, -⟩
  imod dghostVar_alloc (full.flatten ++ cur).length with ⟨%γstart, Hstart⟩
  imod dghostVar_persist $$ Hstart with #Hstart
  icases (monoList_halves _ _).1 $$ Hrecs with ⟨Hrecs, Hlog⟩
  icases (monoList_halves _ _).1 $$ Hfull with ⟨Hfull, Hfull_i⟩
  icases (diskPointsto_half _ _ _ _).1 $$ Hfile with ⟨Hfile, Hfile_i⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : LogNames,
      γ = ⟨γrecs, γdurable, γfull, γstart⟩ := ⟨_, rfl⟩
  ihave #Hlsn : isLSN γ 0 (full.flatten ++ cur) $$ []
  · unfold isLSN
    iexists _
    subst hγ
    iframe Hstart Hlb
    ipureintro; simp
  imod inv_alloc logN ⊤ (logDiskInv γ (filePath dir logfile)) $$ [Hfile_i Hdurable Hfull_i]
    with #Hinv
  · inext
    unfold logDiskInv
    iexists fb, cb, full, cur
    subst hγ
    iframe Hfile_i Hdurable Hfull_i Hlb
    ipureintro; exact ⟨Hfull, Hcb⟩
  iStructNamed «$r0»
  imod sync.init_Mutex
    iprop(∃ s : LogState, ⌜s.Wf⌝ ∗ ownLogMgr «$r0_ptr» γ dir logfile lp s) ⊤ «$v0_ptr»
    $$ «$v0» [currentblk latestLSN lastSavedLSN Hpage Hfile Hfull Hrecs] with ⟨%γm, #Hmutex⟩
  · inext
    iexists ⟨fb, cb, full, cb, cur, 0⟩
    subst hγ
    isplitr
    · ipureintro
      exact ⟨Hfull, Hcb, Hsize⟩
    unfold ownLogMgr isDurable
    rw [show (LogState.mk fb cb full cb cur 0).recs = full.flatten ++ cur from rfl]
    iexists 0, full.flatten ++ cur
    iframe currentblk latestLSN lastSavedLSN Hpage Hfile Hfull Hrecs Hlsn Hdlb
    ipureintro; exact List.prefix_rfl
  ipersist mu
  ipersist fm
  ipersist logfile
  ipersist logpage
  imodintro
  iapply HΦ $$ %«$r0_ptr» %γ
  ihave #Hfields : isLogMgrFields «$r0_ptr» γ dir logfile fm lp $$ []
  · unfold isLogMgrFields; iframe #
  unfold ownLog isDurable isLogMgr
  subst hγ
  iframe Hlog Hdlb
  iexists γm, «$v0_ptr», fm, lp
  iframe #

end proof

end Perennial
