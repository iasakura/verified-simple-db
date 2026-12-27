/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogIterator.Next`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__Next
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.Page__GetBytes
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__moveToBlock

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

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.Next.wp_proof
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG))
    (wp_NewBlockId : github_com.iasakura.verified_simple_db.simpledb.file.NewBlockId.spec (GF := GF) (hG := hG))
    (wp_GetBytes : github_com.iasakura.verified_simple_db.simpledb.file.Page.GetBytes.spec (GF := GF) (hG := hG))
    (wp_moveToBlock : github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.moveToBlock.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.Next.spec (GF := GF) (hG := hG) := fun it rs r => by
  wp_start as Hit
  unfold isLogIterator ownLogIterator
  iNamed Hit
  iNamed Hit
  obtain ⟨Hrs, Hn, Hne⟩ := Hrs
  obtain ⟨Hpglen, Hpos, Hcur⟩ := Hpg
  have hcurlen : (encodeRecords cur).length = diskBlockSize - uint.nat pos := by
    rw [← Hcur, List.length_drop, Hpglen]
  wp_auto
  wp_apply wp_BlockSize
  wp_join iprop(∃ (n pos : w64) (pg : List w8) (full : List (List (List w8)))
      (cur : List (List w8)),
    "Hit" ∷ ownLogIterator it fm { Filename' := logfile, Number' := n } pg pos ∗
    "it" ∷ it_ptr ↦ it ∗
    "#Hfull" ∷ monoListLbOwn γ.full full ∗
    "%Hrs" ∷ ⌜rs = full.flatten ++ cur ∧ full.length = uint.nat n ∧ ∀ l ∈ full, l ≠ []⌝ ∗
    "%Hpg" ∷ ⌜pg.length = diskBlockSize ∧ pg.drop (uint.nat pos) = encodeRecords (cur ++ [r])⌝)
    with [Hfm Hblk Hp Hpos Hpage it] as H
  · -- no record is left in the block: the newest record of the block before
    have hc : cur = [] := encodeRecords_eq_nil (by rw [hcurlen]; decide)
    subst hc
    rw [List.append_nil] at Hrs
    obtain ⟨full', cur', rfl, rfl⟩ := flatten_eq_append Hne Hrs.symm
    have hn1 : uint.nat (n - W64 1) = full'.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at Hn; word
    wp_apply wp_NewBlockId
    wp_apply wp_moveToBlock it fm dir _ { Filename' := logfile, Number' := n - W64 1 } pg _ Hpglen
      $$ [$HisFm Hfm Hblk Hp Hpos Hpage]
    · unfold ownLogIterator
      iexists p
      iframe
    rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
    imod inv_acc_timeless (E := ⊤) (N := logN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
    unfold logDiskInv
    iNamedSuffix HI "_i"
    ihave %Hpre := mono_list_auth_lb_valid $$ Hfull_i Hfull
    -- the invariant says what that block holds
    obtain ⟨pg', hpg', hlog⟩ : ∃ pg', (fb ++ [cb])[uint.nat (n - W64 1)]? = some pg' ∧
        LogPage pg' (cur' ++ [r]) := by
      obtain ⟨t, rfl⟩ := Hpre.2
      have hlt : full'.length < fb.length := by
        rw [Hblocks_i.1.1]; simp only [List.length_append, List.length_cons]; omega
      refine ⟨fb[full'.length], ?_, (Hblocks_i.1.2 full'.length _ _
        (List.getElem?_eq_getElem hlt) (by simp)).1⟩
      rw [hn1, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _, _, pg'
    isplitl [Hfile_i]
    · iframe Hfile_i
      ipureintro; exact hpg'
    iintro Hfile_i
    imod Hmask
    imod HcloseI $$ [Hfile_i Hdurable_i Hfull_i]
    · iexists fb, cb, full, cur
      iframe Hfile_i Hdurable_i Hfull_i Hrecs_i
      ipureintro; exact Hblocks_i
    imodintro
    iintro ⟨Hit, -⟩
    wp_auto
    ihave #Hfull' := monoListLbOwn_le full' (List.prefix_append ..) $$ Hfull
    isplitr
    · ipureintro; rfl
    iexists n - W64 1, _, pg', full', cur'
    iframe Hit it Hfull'
    ipureintro
    exact ⟨⟨rfl, hn1.symm, fun l hl => Hne l (List.mem_append_left _ hl)⟩,
      hlog.length, hlog.records⟩
  · -- the newest record of the block
    have hc : cur ≠ [] := by
      rintro rfl
      rw [encodeRecords_nil, List.length_nil] at hcurlen
      have hb : diskBlockSize = 4096 := rfl
      have hb' : uint.nat (W64 diskBlockSize) = 4096 := by decide
      exact Hif (by word)
    obtain ⟨cur', r', rfl⟩ : ∃ cur' r', cur = cur' ++ [r'] := by
      rcases List.eq_nil_or_concat cur with h | ⟨cur', r', h⟩
      · exact absurd h hc
      · exact ⟨cur', r', by rw [h, List.concat_eq_append]⟩
    rw [← List.append_assoc] at Hrs
    obtain ⟨rfl, h2⟩ := List.append_inj' Hrs rfl
    obtain rfl : r = r' := by simpa using h2
    iexists n, pos, pg, full, cur'
    iframe it Hfull
    isplitl
    · unfold ownLogIterator
      iexists p
      iframe
    · ipureintro; exact ⟨⟨rfl, Hn, Hne⟩, Hpglen, Hcur⟩
  clear Hrs Hn Hne Hpglen Hpos Hcur hcurlen
  iclear Hfull
  iNamed H
  unfold ownLogIterator
  iNamed Hit
  obtain ⟨Hrs, Hn, Hne⟩ := Hrs
  obtain ⟨Hpglen, Hcur⟩ := Hpg
  obtain ⟨hlen, hbytes, hfit, hrest⟩ := record_at (by rw [Hpglen]; decide) Hcur
  have hb : diskBlockSize = 4096 := rfl
  wp_auto
  wp_apply wp_GetBytes _ pg _ (by word) $$ [$Hpage] as %b ⟨Hpage, Hb, Hcap⟩
  rw [hbytes]
  ihave %Hblen := ownSlice_len _ _ _ $$ Hb
  have hpos' : uint.nat (pos + (W64 8 + b.len)) = uint.nat pos + 8 + r.length := by
    obtain ⟨h1, h2⟩ := Hblen; word
  iapply HΦ
  iframe Hb Hcap
  iexists γ, dir, logfile, fm, n, _, pg, full, cur
  iframe HisFm Hinv Hfull
  isplitl
  · iexists p
    iframe
  · ipureintro
    rw [hpos']
    exact ⟨⟨Hrs, Hn, Hne⟩, Hpglen, by omega, hrest⟩

end proof

end Perennial
