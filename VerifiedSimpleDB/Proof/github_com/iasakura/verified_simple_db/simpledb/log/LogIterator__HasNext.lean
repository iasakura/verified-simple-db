/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/log.LogIterator.HasNext`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.log.LogIterator__HasNext
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.file.FileMgr__BlockSize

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

theorem github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.wp_proof
    (wp_BlockSize : github_com.iasakura.verified_simple_db.simpledb.file.FileMgr.BlockSize.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.log.LogIterator.HasNext.spec (GF := GF) (hG := hG) := fun it rs => by
  wp_start as Hit
  unfold isLogIterator ownLogIterator
  iNamed Hit
  iNamed Hit
  obtain ⟨Hrs, Hn, Hne⟩ := Hrs
  obtain ⟨Hpglen, Hpos, Hcur⟩ := Hpg
  wp_auto
  wp_apply wp_BlockSize
  have hbs : uint.Z (W64 diskBlockSize) = 4096 := by decide
  have hbs' : diskBlockSize = 4096 := rfl
  have hcurlen : (encodeRecords cur).length = diskBlockSize - uint.nat pos := by
    rw [← Hcur, List.length_drop, Hpglen]
  wp_if_destruct
  · have hr : rs ≠ [] := by
      rintro rfl
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp Hrs.symm
      rw [encodeRecords_nil] at hcurlen
      simp only [List.length_nil] at hcurlen
      rw [hbs] at Hif
      word
    rw [decide_eq_true hr]
    iapply HΦ
    iexists γ, dir, logfile, fm, n, pos, pg, full, cur
    iframe #
    isplitl
    · iexists p
      iframe
    · ipureintro; exact ⟨⟨Hrs, Hn, Hne⟩, Hpglen, Hpos, Hcur⟩
  · have hc : cur = [] := encodeRecords_eq_nil (by rw [hbs] at Hif; rw [hcurlen]; word)
    subst hc
    have hr : (uint.Z (W64 0) < uint.Z n) ↔ rs ≠ [] := by
      rw [Hrs, List.append_nil]
      constructor
      · intro h0 h
        have : full ≠ [] := by rintro rfl; simp only [List.length_nil] at Hn; word
        obtain ⟨l, full', rfl⟩ := List.exists_cons_of_ne_nil this
        exact Hne l List.mem_cons_self (List.flatten_eq_nil_iff.mp h l List.mem_cons_self)
      · intro h
        have : full.length ≠ 0 := by
          intro h0; rw [List.length_eq_zero_iff.mp h0] at h; exact h rfl
        word
    rw [decide_eq_decide.mpr hr]
    iapply HΦ
    iexists γ, dir, logfile, fm, n, pos, pg, full, []
    iframe #
    isplitl
    · iexists p
      iframe
    · ipureintro; exact ⟨⟨Hrs, Hn, Hne⟩, Hpglen, Hpos, Hcur⟩

end proof

end Perennial
