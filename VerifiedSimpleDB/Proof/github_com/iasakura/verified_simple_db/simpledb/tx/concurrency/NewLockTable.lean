/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/tx/concurrency.NewLockTable`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable
public import Perennial.Spec.sync.NewCond

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode
open github_com.iasakura.verified_simple_db.simpledb.file (BlockId intoValInj_blockId)
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable.wp_proof
    (wp_NewCond : sync.NewCond.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.tx.concurrency.NewLockTable.spec (GF := GF) (hG := hG) := fun R _ => by
  haveI : go.IntoValInj BlockId := intoValInj_blockId (GF := GF) (hG := hG)
  wp_start
  iapply wp_fupd
  wp_auto
  icases «$r0» with Hmutex
  generalize «$r0_ptr» = mu
  wp_apply wp_NewCond (mutexLocker mu) as %cond #Hcond
  wp_apply (wp_map_make1 (K := BlockId) (V := w64)) with %m Hm
  iStructNamed «$r0»
  -- the ghost state
  imod ghost_map_alloc (∅ : GMap BlockId LockKind) with ⟨%γlocks, Hkinds, -⟩
  imod ghost_map_alloc (∅ : GMap BlockId Unit) with ⟨%γtaken, Htaken, -⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : LockTableNames, γ = ⟨γlocks, γtaken⟩ := ⟨_, rfl⟩
  imod sync.init_Mutex iprop(∃ locks : GMap BlockId BlockLocks, ownLockTable m γ R locks) ⊤ mu
    $$ Hmutex [Hm Hkinds Htaken] with ⟨%γm, #Hlock⟩
  · inext
    iexists ∅
    unfold ownLockTable ownLocks
    rw [GMap.fmap_empty, GMap.fmap_empty, show GMap.domSet (∅ : GMap BlockId BlockLocks) = ∅ from
      GMap.fmap_empty _]
    subst hγ
    iframe Hm
    isplitl [Hkinds]
    · iexact Hkinds
    isplitl [Htaken]
    · iexact Htaken
    isplitl
    · iapply BigSepM.bigSepM_empty.2
      itrivial
    · ipureintro
      intro blk b h
      exact absurd h (by simp)
  ipersist mu
  ipersist unlocked
  ipersist locks
  ipersist maxWait
  imodintro
  iapply HΦ $$ %«$r0_ptr» %γ
  unfold isLockTable
  iexists mu, cond, m, _, γm
  iframe #

end proof

end Perennial
