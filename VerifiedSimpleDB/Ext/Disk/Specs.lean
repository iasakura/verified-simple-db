/-
Iris reasoning principles for the disk extension.

* `f d↦{q} bs`: the file `f` consists of the blocks `bs`. A file that does not
  exist is the empty list, and has a points-to as well.
* `diskFiles q d D`: the points-to, with the fraction `q`, of every file whose name is
  in the set `D`, with the contents that `d` gives. The program starts with
  `diskFiles 1 d ⊤` for its initial files `d`. It splits by fraction
  (`diskFiles_halves`) and by set (`diskFiles_split`), and one file can be taken out
  (`diskFiles_take`) and put back with other contents (`diskFiles_put`). A set of names
  can be infinite, so the big separating conjunction over a finite map (as in
  Perennial's `Ext/Fs`) would not cover the files to be created.
* The specs are logically atomic: a file's points-to is needed only during the
  step, so it can come from an invariant.
-/
module

public import Perennial.GooseLang.Lifting
public import Perennial.Golang.Theory
public import VerifiedSimpleDB.Ext.Disk.Impl

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Iris.Algebra OFE ORA

/-! ## Ghost state -/

/-- Partial functions of file names, as maps (iris-lean's `instPartialMapFun`). Not an
abbreviation: functions also have iris-lean's pointwise algebra, which is not the one of
`HeapView`. -/
def DiskMap (V : Type _) := GoString → Option V

open Classical in
instance : LawfulPartialMap DiskMap GoString :=
  inferInstanceAs (LawfulPartialMap (GoString → Option ·) GoString)

/-- The map of a partial function. -/
def DiskMap.of {V : Type _} (f : GoString → Option V) : DiskMap V := f

theorem DiskMap.get?_of {V : Type _} (f : GoString → Option V) (k : GoString) :
    Std.PartialMap.get? (DiskMap.of f) k = f k := rfl

abbrev DiskR := HeapView GoString (Agree (DiscreteO (List (List w8)))) DiskMap

class DiskGpreS (GF : BundledGFunctors) where
  elem : ElemG GF (constOF DiskR)

class DiskGS (GF : BundledGFunctors) where
  elem : ElemG GF (constOF DiskR)
  name : GName

section disk
variable {GF : BundledGFunctors}

def diskAuthMap (d : DiskState) : DiskMap (Agree (DiscreteO (List (List w8)))) :=
  .of fun f => some (toAgree ⟨d f⟩)

/-- The interpretation of the files. -/
def diskCtx (hL : DiskGS GF) (d : DiskState) : IProp GF :=
  iprop(iOwn (E := hL.elem) hL.name (HeapView.Auth (.own 1) (diskAuthMap d)) ∗ ⌜DiskWf d⌝)

/-- The file `f` consists of the blocks `bs`. -/
def diskPointsto (hL : DiskGS GF) (f : GoString) (q : DFrac) (bs : List (List w8)) : IProp GF :=
  iOwn (E := hL.elem) hL.name (HeapView.Frag f q (toAgree ⟨bs⟩))

open Classical in
def diskFilesMap (q : Qp) (d : DiskState) (D : GoString → Prop) :
    DiskMap (DFrac × Agree (DiscreteO (List (List w8)))) :=
  .of fun f => if D f then some (.own q, toAgree ⟨d f⟩) else none

/-- The files whose names are in `D`, with the contents `d`. -/
def diskFiles (hL : DiskGS GF) (q : Qp) (d : DiskState) (D : GoString → Prop) : IProp GF :=
  iOwn (E := hL.elem) hL.name (◯V (diskFilesMap q d D))

instance diskFiles_timeless (hL : DiskGS GF) (q : Qp) (d : DiskState) (D : GoString → Prop) :
    Timeless (diskFiles hL q d D) := by
  letI := hL.elem
  unfold diskFiles; infer_instance

instance diskPointsto_timeless (hL : DiskGS GF) (f : GoString) (q : DFrac)
    (bs : List (List w8)) : Timeless (diskPointsto hL f q bs) := by
  letI := hL.elem
  unfold diskPointsto; infer_instance

theorem disk_lookup (hL : DiskGS GF) (d : DiskState) (f : GoString) (q : DFrac)
    (bs : List (List w8)) :
    ⊢ diskCtx hL d -∗ diskPointsto hL f q bs -∗ ⌜d f = bs⌝ := by
  letI := hL.elem
  unfold diskCtx diskPointsto
  iintro ⟨Ha, -⟩ Hf
  icombine Ha Hf gives %H
  ipureintro
  obtain ⟨v', -, -, Hl, Hv, Hinc⟩ := HeapView.auth_op_frag_valid_total_discrete_iff H
  obtain rfl : toAgree ⟨d f⟩ = v' := Option.some.inj Hl
  exact (congrArg (·.car) (Agree.toAgree_included.mp Hinc)).symm

theorem diskAuthMap_setFile (d : DiskState) (f : GoString) (bs : List (List w8)) :
    diskAuthMap (setFile d f bs) =
      Std.PartialMap.insert (diskAuthMap d) f (toAgree ⟨bs⟩) := by
  refine LawfulPartialMap.equiv_iff_eq.mp fun f' => ?_
  by_cases h : f = f'
  · rw [LawfulPartialMap.get?_insert_eq h]
    simp [diskAuthMap, DiskMap.get?_of, setFile, h]
  · rw [LawfulPartialMap.get?_insert_ne h]
    simp [diskAuthMap, DiskMap.get?_of, setFile, h]

theorem disk_update (hL : DiskGS GF) (d : DiskState) (f : GoString)
    (bs bs' : List (List w8)) (hwf : DiskWf (setFile d f bs')) :
    diskCtx hL d ∗ diskPointsto hL f (.own 1) bs ⊢ |==>
      (diskCtx hL (setFile d f bs') ∗ diskPointsto hL f (.own 1) bs') := by
  letI := hL.elem
  unfold diskCtx diskPointsto
  iintro ⟨⟨Ha, -⟩, Hf⟩
  imod iOwn_update_op (HeapView.update_replace (v2 := toAgree ⟨bs'⟩) (ORA.valid_iff_validN.mpr fun _ => Agree.toAgree_validN))
    $$ [$Ha $Hf] with H
  icases iOwn_op.1 $$ H with ⟨Ha, Hf⟩
  rw [diskAuthMap_setFile]
  imodintro
  iframe Ha Hf
  ipureintro
  exact hwf

/-- `diskFiles` of a pointwise composition of maps. -/
theorem diskFiles_op (hL : DiskGS GF)
    (m m1 m2 : DiskMap (DFrac × Agree (DiscreteO (List (List w8)))))
    (h : ∀ f, Std.PartialMap.get? m f = Std.PartialMap.get? m1 f • Std.PartialMap.get? m2 f) :
    iOwn (GF := GF) (E := hL.elem) hL.name (◯V m : DiskR) ⊣⊢
      iOwn (E := hL.elem) hL.name (◯V m1 : DiskR) ∗ iOwn (E := hL.elem) hL.name (◯V m2 : DiskR) := by
  letI := hL.elem
  obtain rfl : m = m1 • m2 := LawfulPartialMap.equiv_iff_eq.mp fun f => by
    rw [Heap.get?_op]; exact h f
  rw [View.frag_op_eq]
  exact iOwn_op

theorem diskPointsto_half (hL : DiskGS GF) (f : GoString) (q : Qp) (bs : List (List w8)) :
    diskPointsto hL f (.own q) bs ⊣⊢
      diskPointsto hL f (.own (Qp.half q)) bs ∗ diskPointsto hL f (.own (Qp.half q)) bs := by
  letI := hL.elem
  unfold diskPointsto
  refine .trans (.of_eq (congrArg _ ?_)) iOwn_op
  rw [← HeapView.frag_add_op_eqv, Qp.half_add_half, Agree.idemp]

theorem diskPointsto_halves (hL : DiskGS GF) (f : GoString) (bs : List (List w8)) :
    diskPointsto hL f (.own 1) bs ⊣⊢
      diskPointsto hL f (.own (Qp.half 1)) bs ∗ diskPointsto hL f (.own (Qp.half 1)) bs :=
  diskPointsto_half hL f 1 bs

theorem diskPointsto_agree (hL : DiskGS GF) (f : GoString) (q q' : DFrac)
    (bs bs' : List (List w8)) :
    ⊢ diskPointsto hL f q bs -∗ diskPointsto hL f q' bs' -∗ ⌜bs = bs'⌝ := by
  letI := hL.elem
  unfold diskPointsto
  iintro H1 H2
  icombine H1 H2 gives %H
  ipureintro
  exact congrArg (·.car) (toAgree_op_valid_iff_eq.mp (HeapView.frag_op_valid_iff.mp H).2)

theorem diskFiles_halves (hL : DiskGS GF) (d : DiskState) (D : GoString → Prop) :
    diskFiles hL 1 d D ⊣⊢ diskFiles hL (Qp.half 1) d D ∗ diskFiles hL (Qp.half 1) d D := by
  refine diskFiles_op hL _ _ _ fun f => ?_
  simp only [diskFilesMap, DiskMap.get?_of]
  split
  · refine congrArg some (Prod.ext ?_ Agree.idemp.symm)
    exact congrArg DFrac.own (Qp.half_add_half 1).symm
  · rfl

/-- Split a set of files by a predicate on their names. -/
theorem diskFiles_split (hL : DiskGS GF) (q : Qp) (d : DiskState) (D P : GoString → Prop) :
    diskFiles hL q d D ⊣⊢
      diskFiles hL q d (fun f => D f ∧ P f) ∗ diskFiles hL q d (fun f => D f ∧ ¬ P f) := by
  refine diskFiles_op hL _ _ _ fun f => ?_
  simp only [diskFilesMap, DiskMap.get?_of]
  by_cases h : D f <;> by_cases h' : P f <;> simp [h, h'] <;> rfl

/-- Only the contents of the files in `D` matter. -/
theorem diskFiles_congr (hL : DiskGS GF) (q : Qp) (d d' : DiskState) (D : GoString → Prop)
    (h : ∀ f, D f → d f = d' f) : diskFiles hL q d D = diskFiles hL q d' D := by
  unfold diskFiles
  congr 2
  refine LawfulPartialMap.equiv_iff_eq.mp fun f => ?_
  simp only [diskFilesMap, DiskMap.get?_of]
  split
  · rename_i hf; rw [h f hf]
  · rfl

/-- One file out of a set of files. -/
theorem diskFiles_take (hL : DiskGS GF) (q : Qp) (d : DiskState) (D : GoString → Prop)
    (f : GoString) (h : D f) :
    diskFiles hL q d D ⊣⊢
      diskPointsto hL f (.own q) (d f) ∗ diskFiles hL q d (fun f' => D f' ∧ f' ≠ f) := by
  refine diskFiles_op hL _ _ _ fun f' => ?_
  by_cases hf : f = f'
  · subst hf
    rw [LawfulPartialMap.get?_singleton_eq rfl]
    simp [diskFilesMap, DiskMap.get?_of, h]
    rfl
  · rw [LawfulPartialMap.get?_singleton_ne hf]
    simp only [diskFilesMap, DiskMap.get?_of]
    by_cases h' : D f'
    · rw [if_pos h', if_pos ⟨h', Ne.symm hf⟩]; rfl
    · rw [if_neg h', if_neg fun h => h' h.1]; rfl

/-- Put a file back, with new contents. -/
theorem diskFiles_put (hL : DiskGS GF) (q : Qp) (d : DiskState) (D : GoString → Prop)
    (f : GoString) (bs : List (List w8)) (h : D f) :
    diskPointsto hL f (.own q) bs ∗ diskFiles hL q d (fun f' => D f' ∧ f' ≠ f) ⊢
      diskFiles hL q (setFile d f bs) D := by
  refine .trans ?_ (diskFiles_take hL q (setFile d f bs) D f h).2
  rw [diskFiles_congr hL q d (setFile d f bs) _ fun f' h' => by simp [setFile, Ne.symm h'.2]]
  simp [setFile]

theorem disk_local_init (hPre : DiskGpreS GF) (d : DiskState) (hwf : DiskWf d) :
    ⊢@{IProp GF} |==> ∃ hL : DiskGS GF, diskCtx hL d ∗ diskFiles hL 1 d (fun _ => True) := by
  letI := hPre.elem
  imod iOwn_alloc (F := constOF DiskR)
    (HeapView.Auth (.own 1) (diskAuthMap d) • ◯V (diskFilesMap 1 d fun _ => True)) ?_
    with ⟨%γ, H⟩
  · refine View.auth_one_op_frag_valid_iff.mpr fun n f fv hf => ?_
    simp only [diskFilesMap, DiskMap.get?_of, if_true, Option.some.injEq] at hf
    subst hf
    exact ⟨toAgree ⟨d f⟩, .own 1, rfl, ⟨DFrac.valid_own_one, Agree.toAgree_validN⟩,
      none, ordN_refl _⟩
  icases iOwn_op.1 $$ H with ⟨Ha, Hr⟩
  imodintro
  iexists (⟨hPre.elem, γ⟩ : DiskGS GF)
  unfold diskCtx diskFiles
  iframe Ha Hr
  ipureintro
  exact hwf

end disk

instance disk_interp : ExtInterp diskExt where
  LocalGS := DiskGS
  GlobalGS _ := Unit
  localCtx := diskCtx
  globalCtx _ _ := iprop(True)
  PreG := DiskGpreS
  initgP _ := True
  initP d _ := DiskWf d
  globalStart _ _ := iprop(True)
  localStart hL d := diskFiles hL 1 d (fun _ => True)
  global_init _ _ _ _ := by
    iapply bupd_intro; iexists (); isplitl [] <;> itrivial
  local_init _ hPre d _ h := disk_local_init hPre d h

instance disk_init_compat : ExtInitCompat diskExt where
  initgP_of_init _ _ := trivial
  initP_of_init _ _ h := h

/-! ## Lists of blocks -/

theorem writeBlock_length {bs : List (List w8)} {i : Nat} (b : List w8) (h : i < bs.length) :
    (writeBlock bs i b).length = bs.length := by
  simp [writeBlock]; omega

theorem writeBlock_append (bs : List (List w8)) (b : List w8) :
    writeBlock bs bs.length b = bs ++ [b] := by
  simp [writeBlock]

theorem writeBlock_last (bs : List (List w8)) (b b' : List w8) :
    writeBlock (bs ++ [b]) bs.length b' = bs ++ [b'] := by
  simp [writeBlock]

theorem writeBlock_eq_set {bs : List (List w8)} {i : Nat} (b : List w8) (h : i < bs.length) :
    writeBlock bs i b = bs.set i b := by
  rw [writeBlock, List.set_eq_take_append_cons_drop, if_pos h]

theorem DiskWf.write {d : DiskState} (h : DiskWf d) (f : GoString) {i : Nat} {b : List w8}
    (hi : i ≤ (d f).length) (hm : i < diskMaxBlocks) (hb : b.length = diskBlockSize) :
    DiskWf (setFile d f (writeBlock (d f) i b)) := by
  intro f'
  by_cases hf : f = f'
  · subst hf
    simp only [setFile, if_true]
    refine ⟨?_, fun b' hb' => ?_⟩
    · have := (h f).1
      simp [writeBlock]; omega
    · simp only [writeBlock, List.mem_append, List.mem_cons] at hb'
      rcases hb' with hb' | rfl | hb'
      · exact (h f).2 _ (List.mem_of_mem_take hb')
      · exact hb
      · exact (h f).2 _ (List.mem_of_mem_drop hb')
  · simpa only [setFile, hf, if_false] using h f'

/-! ## Specs -/

section lifting
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

abbrev gooseDiskGS : DiskGS GF := extLocalGS diskExt

/- Notations `f d↦{q} bs` and `f d↦ bs`. -/
namespace disk_ext
scoped notation:50 f:51 " d↦{" q "} " bs:50 => diskPointsto gooseDiskGS f q bs
scoped notation:50 f:51 " d↦ " bs:50 => diskPointsto gooseDiskGS f (DFrac.own 1) bs
end disk_ext
open disk_ext

theorem disk_local_ctx_eq (d : DiskState) :
    ExtInterp.localCtx (E := diskExt) (extLocalGS diskExt) d ⊣⊢
      diskCtx (gooseDiskGS (L := L)) d := .rfl

theorem wp_DiskRead [go.IntoValInj GoString] [go.IntoValInj w64]
    (f : GoString) (blk : w64) (Φ : val → IProp GF) :
    (|={E,∅}=> ∃ (q : DFrac) (bs : List (List w8)) (b : List w8), f d↦{q} bs ∗
        ⌜bs[uint.nat blk]? = some b⌝ ∗
        (⌜b.length = diskBlockSize⌝ -∗ f d↦{q} bs ={∅,E}=∗ Φ #b))
    ⊢ WP (ExternalOp diskExt.name "Read" (Val (PairV (#f) (#blk)))) @ s; E {{ Φ }} := by
  iintro HAU
  iapply wp_extStep "Read" (PairV (#f) (#blk)) Φ (by simp [val.isPanic])
  iintro %h %d %g Hheap Hl Hg
  imod HAU with ⟨%q, %bs, %b, Hf, %Hb, Hclose⟩
  icases (disk_local_ctx_eq d).mp $$ Hl with Hl
  ihave %Heq := disk_lookup $$ Hl Hf
  subst Heq
  ihave %Hwf : ⌜DiskWf d⌝ $$ [Hl]
  · unfold diskCtx; icases Hl with ⟨-, %H⟩; ipureintro; exact H
  imodintro
  isplitr
  · ipureintro; exact ⟨_, h, d, g, rfl, f, blk, b, rfl, Hb, rfl, rfl⟩
  inext
  iintro %e' %h' %d' %g' %Hst _
  obtain ⟨rfl, f', blk', b', Hv, Hb', rfl, rfl⟩ := Hst
  obtain ⟨H1, H2⟩ := val.PairV.inj Hv
  obtain rfl := go.intoVal_inj H1
  obtain rfl := go.intoVal_inj H2
  obtain rfl := Option.some.inj (Hb.symm.trans Hb')
  imod Hclose $$ [] Hf with HΦ
  · ipureintro; exact (Hwf f).2 _ (List.mem_of_getElem? Hb)
  imodintro
  iframe Hheap Hg
  isplitl [Hl]
  · iapply (disk_local_ctx_eq _).mpr; iexact Hl
  iapply wp_value'
  iexact HΦ

theorem wp_DiskSize [go.IntoValInj GoString] (f : GoString) (Φ : val → IProp GF) :
    (|={E,∅}=> ∃ (q : DFrac) (bs : List (List w8)), f d↦{q} bs ∗
        (∀ n : w64, ⌜uint.nat n = bs.length ∧ bs.length ≤ diskMaxBlocks⌝ -∗
          f d↦{q} bs ={∅,E}=∗ Φ #n))
    ⊢ WP (ExternalOp diskExt.name "Size" (Val (#f))) @ s; E {{ Φ }} := by
  iintro HAU
  iapply wp_extStep "Size" (#f) Φ (by simp)
  iintro %h %d %g Hheap Hl Hg
  imod HAU with ⟨%q, %bs, Hf, Hclose⟩
  icases (disk_local_ctx_eq d).mp $$ Hl with Hl
  ihave %Heq := disk_lookup $$ Hl Hf
  subst Heq
  ihave %Hwf : ⌜DiskWf d⌝ $$ [Hl]
  · unfold diskCtx; icases Hl with ⟨-, %H⟩; ipureintro; exact H
  imodintro
  isplitr
  · ipureintro; exact ⟨_, h, d, g, rfl, f, rfl, rfl, rfl⟩
  inext
  iintro %e' %h' %d' %g' %Hst _
  obtain ⟨rfl, f', Hv, rfl, rfl⟩ := Hst
  obtain rfl := go.intoVal_inj Hv
  imod Hclose $$ %(W64 (d' f).length) [] Hf with HΦ
  · ipureintro
    have := (Hwf f).1
    refine ⟨?_, this⟩
    unfold diskMaxBlocks at this
    word
  imodintro
  iframe Hheap Hg
  isplitl [Hl]
  · iapply (disk_local_ctx_eq _).mpr; iexact Hl
  iapply wp_value'
  iexact HΦ

theorem wp_DiskWrite [go.Semantics] [go.IntoValInj GoString] [go.IntoValInj w64]
    (f : GoString) (blk : w64) (data : List w8) (hdata : data.length = diskBlockSize)
    (Φ : val → IProp GF) :
    (|={E,∅}=> ∃ bs : List (List w8), f d↦ bs ∗ ⌜uint.nat blk ≤ bs.length⌝ ∗
        (f d↦ (writeBlock bs (uint.nat blk) data) ={∅,E}=∗ Φ #()))
    ⊢ WP (ExternalOp diskExt.name "Write" (Val (PairV (PairV (#f) (#blk)) (#data)))) @ s; E
        {{ Φ }} := by
  iintro HAU
  iapply wp_extStep "Write" (PairV (PairV (#f) (#blk)) (#data)) Φ (by simp [val.isPanic])
  iintro %h %d %g Hheap Hl Hg
  by_cases hm : uint.nat blk < diskMaxBlocks
  · imod HAU with ⟨%bs, Hf, %Hle, Hclose⟩
    icases (disk_local_ctx_eq d).mp $$ Hl with Hl
    ihave %Heq := disk_lookup $$ Hl Hf
    subst Heq
    ihave %Hwf : ⌜DiskWf d⌝ $$ [Hl]
    · unfold diskCtx; icases Hl with ⟨-, %H⟩; ipureintro; exact H
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, h, _, g, rfl, f, blk, data, rfl, hdata, .inl ⟨hm, Hle, rfl, rfl⟩⟩
    inext
    iintro %e' %h' %d' %g' %Hst _
    obtain ⟨rfl, f', blk', data', Hv, -, Hst⟩ := Hst
    obtain ⟨H1, H3⟩ := val.PairV.inj Hv
    obtain ⟨H1, H2⟩ := val.PairV.inj H1
    obtain rfl := go.intoVal_inj H1
    obtain rfl := go.intoVal_inj H2
    obtain rfl := go.intoVal_inj (V := List w8) H3
    obtain ⟨-, -, rfl, rfl⟩ | ⟨hm', -⟩ := Hst
    · imod disk_update _ d f _ _ (Hwf.write f Hle hm hdata) $$ [$Hl $Hf] with ⟨Hl, Hf⟩
      imod Hclose $$ Hf with HΦ
      imodintro
      iframe Hheap Hg
      isplitl [Hl]
      · iapply (disk_local_ctx_eq _).mpr; iexact Hl
      iapply wp_value'
      iexact HΦ
    · omega
  · iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplitr
    · ipureintro
      exact ⟨_, h, _, g, rfl, f, blk, data, rfl, hdata, .inr ⟨by omega, rfl, rfl⟩⟩
    inext
    iintro %e' %h' %d' %g' %Hst _
    obtain ⟨rfl, f', blk', data', Hv, -, Hst⟩ := Hst
    obtain ⟨H1, H3⟩ := val.PairV.inj Hv
    obtain ⟨H1, H2⟩ := val.PairV.inj H1
    obtain rfl := go.intoVal_inj H1
    obtain rfl := go.intoVal_inj H2
    obtain ⟨hm', -⟩ | ⟨-, rfl, rfl⟩ := Hst
    · omega
    · imod Hclose
      imodintro
      iframe Hheap Hl Hg
      iapply wp_AngelicExit

end lifting

end Perennial
