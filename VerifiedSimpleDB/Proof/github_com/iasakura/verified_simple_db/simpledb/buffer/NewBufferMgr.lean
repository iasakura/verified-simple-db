/-
The proof of `github.com/iasakura/verified-simple-db/simpledb/buffer.NewBufferMgr`.
-/
module

public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr
public import VerifiedSimpleDB.Spec.github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer
public import Perennial.Spec.sync.NewCond

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext
open github_com.iasakura.verified_simple_db.simpledb.file
  (BlockId isFileMgr ownPage filePath intAt bytesAt encodeInt updateBytes)
open github_com.iasakura.verified_simple_db.simpledb.log (Record isLogMgr isLSN isDurable monoList_halves
  monoList_update_halves)
open github_com.iasakura.verified_simple_db.simpledb.buffer

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.buffer.Assumptions]

theorem github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr.wp_proof
    (wp_newBuffer : github_com.iasakura.verified_simple_db.simpledb.buffer.newBuffer.spec (GF := GF) (hG := hG))
    (wp_NewCond : sync.NewCond.spec (GF := GF) (hG := hG)) :
    github_com.iasakura.verified_simple_db.simpledb.buffer.NewBufferMgr.spec (GF := GF) (hG := hG) := fun fm lm γl dir logfile numbuffs d blks Hnodup Hblks files Hfnodup Hdata => by
  wp_start as ⟨#HisFm, #HisLm, Hfiles⟩
  iapply wp_fupd
  wp_auto
  icases «$r0» with Hmutex
  generalize «$r0_ptr» = m
  -- the ghost state
  iapply fupd_wp
  imod ownBlocks_alloc blks Hnodup with ⟨%γblocks, %blocks, Hblocks, %Hb, Hown⟩
  imod mono_list_own_alloc (blks.map fun m => ((m.1, [.initial m.2]) : FlushedBlock))
    with ⟨%γflushed, Hflushed, #Hflushed_lb⟩
  imod ghost_map_alloc (∅ : GMap Loc (Option BlockId)) with ⟨%γpins, Hpinned, -⟩
  imod ownSizes_alloc (fun f => (d (filePath dir f)).length) files Hfnodup
    with ⟨%γsizes, %sizes, Hsizes_i, %Hsizes, Hsizes⟩
  imod monoListLbOwn_nil (A := Record) γl.durable with #Hnil
  icases (monoList_halves _ _).1 $$ Hflushed with ⟨Hflushed, Hflushed_i⟩
  ihave #Hnil' : isDurable γl [] $$ []
  · unfold isDurable; iexact Hnil
  obtain ⟨γ, hγ⟩ : ∃ γ : BufferNames, γ = ⟨γl, γblocks, γflushed, γpins, γsizes⟩ := ⟨_, rfl⟩
  icases (ghostMapAuth_halves _ _).1 $$ Hblocks with ⟨Hblocks, Hblocks_i⟩
  imod inv_alloc bufN ⊤ (bufferDiskInv γ dir logfile) $$ [Hfiles Hflushed_i Hblocks_i Hsizes_i] with #Hinv
  · inext
    unfold bufferDiskInv
    iexists d, _, blocks, sizes
    subst hγ
    iframe Hfiles Hflushed_i Hblocks_i Hsizes_i
    isplitr
    · ipureintro; exact .initial Hblks
    isplitr
    · ipureintro; exact (BufferMgrState.Wf.initial [] (fun m hm => (Hblks m hm).2.2) Hb).flushed
    isplitl
    · iapply noLogs_initial (γ := ⟨γl, γblocks, γflushed, γpins, γsizes⟩) blks $$ Hnil'
    · ipureintro
      intro f n hf
      obtain ⟨hm, rfl⟩ := (Hsizes _ _).mp hf
      exact ⟨Hdata _ hm, rfl⟩
  ihave Hpinned : ownPinned γ [] $$ [Hpinned]
  · unfold ownPinned
    iexists ∅
    subst hγ
    iframe Hpinned
    ipureintro; exact fun _ _ h => absurd h (by simp)
  clear Hsizes Hdata Hfnodup
  imodintro
  ihave #HisLm' : isLogMgr lm γ.log dir logfile $$ []
  · subst hγ; iexact HisLm
  ipersist mu
  -- the buffers
  ihave HI : (∃ (i : w64) (sl : GoSlice) (bufs : List Loc),
      "numbuffs" ∷ numbuffs_ptr ↦ numbuffs ∗ "lm" ∷ lm_ptr ↦ lm ∗ "fm" ∷ fm_ptr ↦ fm ∗
      "bufferpool" ∷ bufferpool_ptr ↦ sl ∗ "i" ∷ i_ptr ↦ i ∗
      "Hsl" ∷ sl ↦* bufs ∗ "Hcap" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗
      "#Hmus" ∷ ([∗list] b ∈ bufs, b.[Buffer, go!"mu"] ↦□ m) ∗
      "Hbufs" ∷ ([∗list] s ∈ bufs.map BufferState.empty, ownBuffer γ dir logfile s) ∗
      "Hpinned" ∷ ownPinned γ bufs ∗
      "%Hi" ∷ ⌜bufs.length = uint.nat i ∧ uint.nat i ≤ uint.nat numbuffs ∧ ∀ b ∈ bufs, b ≠ null⌝ :
        IProp GF) $$ [numbuffs lm fm bufferpool i Hpinned]
  · iexists W64 0, slice.nil, []
    iframe numbuffs lm fm bufferpool i Hpinned
    isplitl
    · iapply ownSlice_nil
    isplitl
    · iapply ownSliceCap_nil
    isplitl
    · iapply BigSepL.bigSepL_nil.2
      itrivial
    isplitl
    · rw [List.map_nil]
      iapply BigSepL.bigSepL_nil.2
      itrivial
    · ipureintro; exact ⟨rfl, by word, fun _ h => absurd h List.not_mem_nil⟩
  wp_for HI
  obtain ⟨Hlen, Hile, Hnull⟩ := Hi
  wp_if_destruct
  · have Hlt : uint.Z i < uint.Z numbuffs := Hif
    wp_apply wp_newBuffer $$ [$HisFm $HisLm' $Hinv] as %b ⟨#Hmu, %Hbnull, Hmem⟩
    ihave %Hnew := ownBufferMem_ne $$ Hmem Hbufs
    iapply fupd_wp
    imod ownPinned_insert Hnew $$ Hpinned with ⟨Hpinned, Hunpinned⟩
    imodintro
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := Loc) (t := go.GoType.PointerType Buffer.ty) [b]
    wp_auto
    rw [show go.arrayLiteralSize [KeyedElement none
      (ElementExpression (go.GoType.PointerType Buffer.ty) #b)] = 1 from rfl]
    isplitl []
    · ipureintro; rfl
    iintro %tmp ⟨Htmp, -⟩
    wp_auto
    wp_apply wp_slice_append (V := Loc) (t := go.GoType.PointerType Buffer.ty) sl bufs _ [b]
      (DFrac.own 1) $$ [$Hsl $Hcap $Htmp] as %sl' ⟨Hsl, Hcap, -⟩
    wp_for_post
    iframe HΦ «$res0» Hmutex Hblocks Hown Hflushed Hsizes
    iexists _, sl', bufs ++ [b]
    iframe numbuffs lm fm bufferpool i Hsl Hcap Hpinned
    isplitr
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hmus Hmu
    isplitl
    · rw [List.map_append, List.map_cons, List.map_nil]
      iapply BigSepL.bigSepL_snoc.2
      iframe Hbufs
      unfold ownBuffer
      iframe Hmem
      rw [show (BufferState.empty b).pins = 0 from rfl, unpinnedFrac_zero,
        show (BufferState.empty b).ptr = b from rfl, show (BufferState.empty b).blk = none from rfl]
      iexact Hunpinned
    · ipureintro
      refine ⟨by rw [List.length_append, Hlen, List.length_singleton]; clear Hif; word, by clear Hif; word,
        fun b' hb' => ?_⟩
      rcases List.mem_append.mp hb' with h | h
      · exact Hnull _ h
      · rw [List.mem_singleton.mp h]; exact Hbnull
  · have Hend : uint.nat i = uint.nat numbuffs := by
      have Hge : ¬ uint.Z i < uint.Z numbuffs := Hif
      clear Hif
      word
    wp_apply wp_NewCond (mutexLocker m) as %cond #Hcond
    iStructNamed «$r0»
    imod ownSlice_persist $$ Hsl with #Hsl
    ihave #Hisflushed : ([∗list] m ∈ blks, isFlushed γ m.1 [.initial m.2]) $$ []
    · subst hγ
      iapply isFlushed_initial (γ := ⟨γl, γblocks, γflushed, γpins, γsizes⟩) blks $$ Hflushed_lb
    imod sync.init_Mutex iprop(∃ σ : BufferMgrState, ⌜σ.Wf⌝ ∗
        ownBufferMgr «$r0_ptr» γ dir logfile bufs σ) ⊤ m
      $$ Hmutex [numAvailable Hblocks Hflushed Hbufs Hpinned] with ⟨%γm, #Hlock⟩
    · inext
      iexists .initial bufs blocks blks
      isplitr
      · ipureintro; exact .initial bufs (fun m hm => (Hblks m hm).2.2) Hb
      unfold ownBufferMgr
      rw [available_initial, Hlen, Hend, w64_to_nat_id,
        show (BufferMgrState.initial bufs blocks blks).bufs = bufs.map .empty from rfl,
        show (BufferMgrState.initial bufs blocks blks).blocks = blocks from rfl,
        show (BufferMgrState.initial bufs blocks blks).flushed =
          blks.map fun m => (m.1, [.initial m.2]) from rfl]
      iframe numAvailable Hbufs Hpinned
      subst hγ
      iframe Hblocks Hflushed
      ipureintro
      rw [List.map_map]
      exact List.map_id _
    ipersist mu
    ipersist unpinned
    ipersist bufferpool
    ipersist maxWait
    ipersist fm
    imodintro
    iapply HΦ $$ %«$r0_ptr» %γ
    isplitr
    · unfold isBufferMgr isBufferPool isBufferLock
      iexists m, cond, bufs, _, γm, fm
      iframe #
      iexists sl
      iframe #
      ipureintro; exact Hnull
    isplitr
    · ipureintro; rw [hγ]
    isplitl [Hown]
    · iapply BigSepL.bigSepL_sep_eqv.2
      iframe Hisflushed
      unfold ownBlock
      subst hγ
      iexact Hown
    · unfold ownSize
      subst hγ
      iexact Hsizes

end proof

end Perennial
