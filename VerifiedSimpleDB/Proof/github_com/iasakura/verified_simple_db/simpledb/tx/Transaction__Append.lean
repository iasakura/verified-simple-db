/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.Transaction.Append`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.Transaction__Append
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr__XLock
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr__Append
public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionSteps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery
open github_com.iasakura.verified_simple_db.simpledb.tx

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Append.wp_proof
    (wp_endOfFile : github_com.iasakura.verified_simple_db.simpledb.tx.endOfFile.spec (GF := GF) (hG := hG))
    (wp_XLock : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.ConcurrencyMgr.XLock.spec (GF := GF) (hG := hG))
    (wp_Append : github_com.iasakura.verified_simple_db.simpledb.buffer.BufferMgr.Append.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.Transaction.Append.spec (GF := GF) (hG := hG) := fun tx γ t v f => by
  wp_start as ⟨Htx, #Hf⟩
  irename HΦ => HAU
  iapply wp_fupd
  unfold ownTransaction
  icases Htx with ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, Htx⟩
  iNamedSuffix Htx "_t"
  ihave #Hl : isLockable γ (endBlock f) $$ []
  · unfold isDatabaseFile; iexact Hf
  iapply fupd_wp
  imod isLockable_isBlockLock $$ Hlockable_t Hl with #Hlock
  imodintro
  wp_auto
  wp_apply wp_endOfFile
  wp_apply wp_XLock cm γ.locks (lockResource γ) locks (endBlock f) $$ [$Hcm_t $Hlock] as %ok Hok
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases ownLocked_noXLock $$ Hlocked_t Hok with ⟨%locks', Hcm_t, Hlocked_t⟩
    wp_auto
    rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
    imod HAU with ⟨%db, Hdb, HcloseAU⟩
    imod HcloseAU $$ %(Perennial.zero_val BlockId) %false [Hdb] with HΦ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hdb
    imodintro
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks', old
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hcm_t Hlocked_t Hbl_t
  | true =>
    simp only [↓reduceIte]
    icases Hok with ⟨Hcm_t, HR⟩
    ihave Hlocked_t := ownLocked_xlock $$ Hlocked_t HR
    have hk : (locks.insert (endBlock f) .xlock) !! endBlock f = some .xlock := GMap.lookup_insert _ _ _
    icases ownLocked_size hk $$ Hlocked_t with ⟨%n, -, Hn, Hlocked_t⟩
    rw [show LockKind.xlock.frac = 1 from rfl]
    unfold ownSizePart
    icases Hn with ⟨Hn, He, #Hblks⟩
    ihave #HisBm := isRecovery_isBufferMgr $$ Hrec_t
    wp_auto
    wp_apply wp_Append bm γ.recovery.buffer dir logfile f n $$ [$HisBm $Hn]
      as %k ⟨%hk', Hn, Hblk, #Hflushed⟩
    obtain ⟨blk, hblk⟩ : ∃ blk : BlockId, blk = { Filename' := f, Number' := k } := ⟨_, rfl⟩
    rw [← hblk]
    have hf : blk.Filename' = f := by rw [hblk]
    have hnum : uint.nat blk.Number' = n := by rw [hblk]; exact hk'.1
    have hne : blk.Number' ≠ endNumber := by
      have h2 := hk'.2
      unfold diskMaxBlocks at h2
      intro h
      rw [h] at hnum
      unfold endNumber at hnum
      have : uint.nat (W64 18446744073709551615) = 18446744073709551615 := by word
      omega
    imod isRecovery_newBlock $$ Hrec_t Hblk Hflushed with Hc
    -- the new block is in the database from here on
    rw [show (⊤ \ ∅ : CoPset) = ⊤ from Std.LawfulSet.diff_empty]
    imod HAU with ⟨%db, Hdb, HcloseAU⟩
    unfold ownDatabase
    iNamedSuffix Hdb "_d"
    ihave %hs := ghost_map_lookup $$ Hsizes_d He
    have hs' : db.sizes !! blk.Filename' = some (uint.nat blk.Number') := by rw [hf, hnum]; exact hs
    have hnew : db.blocks !! blk = none := by
      cases h : db.blocks !! blk with
      | none => rfl
      | some _ =>
        obtain ⟨n', h1, h2⟩ := (Hdb_d.blocks blk).mp (by rw [h]; rfl)
        rw [hs'] at h1
        obtain rfl := Option.some.inj h1
        omega
    imod ghost_map_update (n + 1) $$ Hsizes_d He with ⟨Hsizes_d, He⟩
    imod ghost_map_insert blk zeroBlock hnew $$ Hdb_d with ⟨Hdb_d, Hb⟩
    imod HcloseAU $$ %blk %true [Hsizes_d Hdb_d] with HΦ
    · simp only [↓reduceIte]
      isplitr
      · ipureintro; exact ⟨hf, by rw [← hf]; exact hs'⟩
      rw [show (db.append blk).blocks = db.blocks.insert blk zeroBlock from rfl,
        show (db.append blk).sizes = db.sizes.insert f (n + 1) by
          show db.sizes.insert blk.Filename' (uint.nat blk.Number' + 1) = _
          rw [hf, hnum]]
      iframe Hsizes_d Hdb_d
      ipureintro; exact Database.Wf.append Hdb_d hs'
    imod isLockable_alloc (blk := blk) $$ Hlockable_t [Hc Hb] with #Hl'
    · unfold lockResource ownBlockPart
      rw [ite_eq_right hne]
      iexists zeroBlock
      iframe Hc Hb
      ipureintro; exact List.length_replicate
    ihave #Hdbblk : isDatabaseBlock γ blk $$ []
    · unfold isDatabaseBlock isBlock
      iframe Hl'
      isplitl
      · iexists _; iexact Hflushed
      · ipureintro; exact hne
    imodintro
    iapply HΦ
    simp only [↓reduceIte]
    iframe Hdbblk
    rw [hnum]
    ihave Hlocked_t := Hlocked_t $$ %(n + 1) [Hn He]
    · iframe Hn He
      rw [List.range_succ]
      iapply BigSepL.bigSepL_snoc.2
      iframe Hblks
      rw [show fileBlock f n = blk by
        rw [hblk]; unfold fileBlock; rw [← hk'.1]; congr 1; word]
      iexact Hdbblk
    rw [show (v.size f _).pins = v.pins from rfl]
    iexists fm, bm, rm, cm, bl, dir, logfile, lm, locks.insert (endBlock f) .xlock, old
    iframe fm_t bm_t recoveryMgr_t concurMgr_t bufs_t HisFm_t Hrec_t Hrm_t Hlockable_t
    iframe Htx_t Hcm_t Hlocked_t Hbl_t

end proof

end Perennial
