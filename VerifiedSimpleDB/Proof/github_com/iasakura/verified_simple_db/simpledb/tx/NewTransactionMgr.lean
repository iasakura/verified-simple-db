/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx.NewTransactionMgr`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr.wp_proof
    (wp_Recover : github_com.iasakura.verified_simple_db.simpledb.tx.recovery.Recover.spec (GF := GF) (hG := hG))
    (wp_NewLockTable : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.NewTransactionMgr.spec (GF := GF) (hG := hG) := fun fm lm bm γ dir logfile log recs db hcrashed hwf hsize => by
  wp_start as ⟨#HisFm, #HisLm, #HisBm, Hlog, #Hzero, Hblocks, Hsizes⟩
  iapply wp_fupd
  wp_auto
  ihave #Hfl : ([∗map] blk ↦ c ∈ db.blocks, isFlushed γ blk [.initial c]) $$ [Hblocks]
  · iapply BigSepM.bigSepM_mono ?_ $$ Hblocks
    intro blk c _
    iintro ⟨-, $⟩
  wp_apply wp_Recover lm bm γ dir logfile log recs db.blocks hcrashed $$ [$HisLm $HisBm $Hlog $Hzero $Hblocks]
    as %γr %start ⟨%hγ, #Hrec, Hnumbers, #Hstart, %hstart, Hblocks⟩
  subst hγ
  iapply fupd_wp
  imod ghost_map_alloc start.blocks with ⟨%γblocks, Hdb, He⟩
  imod ghost_map_alloc db.sizes with ⟨%γsizes, Hdbsizes, Hs⟩
  imod ghost_map_alloc (∅ : GMap BlockId Unit) with ⟨%γlockable, Hlockable, -⟩
  imodintro
  obtain ⟨γ0, hγ0⟩ : ∃ γ0 : TxNames, γ0 = ⟨γr, ⟨γblocks, γblocks⟩, γblocks, γsizes, γlockable⟩ := ⟨_, rfl⟩
  wp_apply wp_NewLockTable (lockResource γ0) as %lt %γl #Hlt
  obtain ⟨γt, hγt⟩ : ∃ γt : TxNames, γt = { γ0 with locks := γl } := ⟨_, rfl⟩
  rw [← lockResource_locks γ0 γl, ← hγt]
  have hr : γt.recovery = γr := by rw [hγt, hγ0]
  have hb : γt.blocks = γblocks := by rw [hγt, hγ0]
  have hs : γt.sizes = γsizes := by rw [hγt, hγ0]
  have hl : γt.lockable = γlockable := by rw [hγt, hγ0]
  have hk : γt.locks = γl := by rw [hγt]
  rw [← hr, ← hb, ← hs, ← hl, ← hk]
  iStructNamed «$r0»
  ipersist fm
  ipersist lm
  ipersist bm
  ipersist locktbl
  ipersist mu
  imod inv_alloc txN ⊤ (lockableInv (GF := GF) γt) $$ [Hlockable] with #Hinv
  · inext
    unfold lockableInv
    iexists ∅
    iframe Hlockable
    iapply BigSepM.bigSepM_empty.2
    itrivial
  imod sync.init_Mutex iprop(∃ n : w64, «$r0_ptr».[TransactionMgr, go!"lastTxnum"] ↦ n ∗
      ownNumbers γt.recovery (uint.nat n + 1)) ⊤ _ $$ «$v4» [lastTxnum Hnumbers] with ⟨%γm, #Hmu⟩
  · inext
    iexists _
    iframe lastTxnum
    rw [show uint.nat (0 : w64) + 1 = 1 from rfl]
    iexact Hnumbers
  -- the blocks
  have hne : ∀ blk, (db.blocks !! blk).isSome → blk.Number' ≠ endNumber := fun blk h he => by
    obtain ⟨n, h1, h2⟩ := (hwf.blocks blk).mp h
    have h3 := hsize _ _ h1
    rw [he] at h2
    unfold endNumber at h2
    have : uint.nat (W64 18446744073709551615) = 18446744073709551615 := by word
    omega
  ihave He : ([∗map] blk ↦ c ∈ db.blocks, ghostMapElem γt.blocks blk (.own 1) (recoverBlock recs blk c)) $$ [He]
  · icases (BigSepM.bigSepM_impl_strong (M := GMap BlockId) (M₂ := GMap BlockId) (m₂ := db.blocks)
      (Ψ := fun blk c => ghostMapElem (GF := GF) γt.blocks blk (.own 1) (recoverBlock recs blk c)))
      $$ [He] with ⟨$, -⟩
    iframe He
    imodintro
    iintro %blk %c H %hc
    have hc : db.blocks !! blk = some c := hc
    have hl : Std.PartialMap.get? (M := GMap BlockId) start.blocks blk = some (recoverBlock recs blk c) := by
      show start.blocks !! blk = _
      rw [hstart, hc, Option.map_some]
    simp only [hl, Option.elim_some]
    iexact H
  have hlen : ∀ blk c, db.blocks !! blk = some c → (recoverBlock recs blk c).length = diskBlockSize :=
    fun blk c h => recoverBlock_length (fun t u hu => (hcrashed.update t u hu).1) (hwf.length blk c h)
  imod isDatabaseBlock_alloc hne hlen $$ Hinv Hblocks He Hfl with #Hblks
  imod isDatabaseFile_alloc hwf hsize $$ Hinv Hblks Hsizes Hs with #Hfiles
  imodintro
  iapply HΦ $$ %_ %γt %start
  iframe Hstart Hblks Hfiles
  isplitr
  · ipureintro; rfl
  isplitr
  · unfold isTransactionMgr
    iexists _, _, _, _, _, dir, logfile, γm
    iframe #
  isplitr
  · ipureintro; exact hstart
  unfold ownDatabase
  iframe Hdb Hdbsizes
  ipureintro
  refine ⟨fun blk => ?_, fun blk c h => ?_⟩
  · show (start.blocks !! blk).isSome ↔ _
    rw [hstart, Option.isSome_map]
    exact hwf.blocks blk
  · have h : start.blocks !! blk = some c := h
    rw [hstart] at h
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hlen blk c0 h0

end proof

end Perennial
