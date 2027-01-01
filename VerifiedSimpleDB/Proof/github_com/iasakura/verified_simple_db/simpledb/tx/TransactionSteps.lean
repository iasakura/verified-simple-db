/-
The steps of the ghost state of a transaction: what it has with its locks (`ownLocked`), and the block
identifiers that transactions can lock (`lockableInv`).
-/
module

public import VerifiedSimpleDB.Proof.github_com.iasakura.verified_simple_db.simpledb.tx.TransactionBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode disk_ext

namespace github_com.iasakura.verified_simple_db.simpledb.tx

open github_com.iasakura.verified_simple_db.simpledb.file
open github_com.iasakura.verified_simple_db.simpledb.log
open github_com.iasakura.verified_simple_db.simpledb.buffer
open github_com.iasakura.verified_simple_db.simpledb.tx.concurrency
open github_com.iasakura.verified_simple_db.simpledb.tx.recovery

section pure
variable [GooseExts]

theorem TxView.lookup_read (v : TxView) (blk blk' : BlockId) (c : DiskBlock) :
    (v.read blk c).reads !! blk' = (v.reads !! blk').or (if blk = blk' then some c else none) := by
  unfold TxView.read
  simp only [GMap.lookup_union, GMap.lookup_singleton_iff]

theorem TxView.read_read (v : TxView) (blk : BlockId) (c : DiskBlock) :
    (v.read blk c).read blk c = v.read blk c := by
  have h : (v.read blk c).reads ∪ {[blk := c]} = (v.read blk c).reads := GMap.ext fun blk' => by
    rw [GMap.lookup_union, GMap.lookup_singleton_iff, TxView.lookup_read]
    cases v.reads !! blk' <;> split <;> rfl
  show { v.read blk c with reads := (v.read blk c).reads ∪ {[blk := c]} } = _
  rw [h]

/-- After a read, the transaction knows the contents of the block. -/
theorem TxView.block_read {v : TxView} {blk : BlockId} {c : DiskBlock}
    (h : ∀ c', v.block blk = some c' → c' = c) : (v.read blk c).block blk = some c := by
  unfold TxView.block at h ⊢
  rw [TxView.lookup_read, ite_eq_left rfl]
  show (v.writes !! blk).or _ = _
  cases h1 : v.writes !! blk with
  | some c' => rw [h1] at h; rw [h c' rfl]; rfl
  | none =>
    rw [h1] at h
    cases h2 : v.reads !! blk with
    | some c' => rw [h2] at h; rw [h c' rfl]; rfl
    | none => rfl

/-- What the transaction finds in a block is its own last write, or else what the committed
transactions have left. -/
theorem TxView.Agrees.found {v : TxView} {db : Database} {blk : BlockId} {c : DiskBlock}
    (h : ∀ c', v.block blk = some c' → c' = c) (H : (v.read blk c).Agrees db) :
    (v.block blk).or (db.blocks !! blk) = some c := by
  cases h1 : v.block blk with
  | some c' => rw [h c' h1]; rfl
  | none =>
    refine H.reads blk c ?_
    rw [TxView.lookup_read, ite_eq_left rfl]
    unfold TxView.block at h1
    cases h2 : v.reads !! blk with
    | some c' => rw [h2] at h1; cases h3 : v.writes !! blk <;> rw [h3] at h1 <;> cases h1
    | none => rfl

theorem TxView.Locked.length_block {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} (H : v.Locked locks old) {blk : BlockId} {c : DiskBlock}
    (h : v.block blk = some c) : c.length = diskBlockSize := by
  refine H.length blk c ?_
  unfold TxView.block at h
  cases hw : v.writes !! blk with
  | some c' => rw [hw] at h; exact .inr h
  | none => rw [hw] at h; exact .inl h

/-- The transaction gets a lock. -/
theorem TxView.Locked.insert {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} (H : v.Locked locks old) {blk : BlockId} {k : LockKind}
    (hk : locks !! blk = some .xlock → k = .xlock) : v.Locked (locks.insert blk k) old := by
  have hs : ∀ blk', (locks !! blk').isSome → ((locks.insert blk k) !! blk').isSome := by
    intro blk' h
    rw [GMap.lookup_insert_eq_iff]
    split
    · rfl
    · exact h
  refine ⟨fun blk' h => ⟨hs _ (H.reads _ h).1, (H.reads _ h).2⟩, fun blk' h => ?_,
    fun f h => hs _ (H.sizes f h), H.old, H.length⟩
  refine ⟨?_, (H.writes _ h).2⟩
  rw [GMap.lookup_insert_eq_iff]
  split
  · rename_i e; subst e; rw [hk (H.writes _ h).1]
  · exact (H.writes _ h).1

theorem TxView.Locked.read {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} (H : v.Locked locks old) {blk : BlockId} {k : LockKind}
    (hk : locks !! blk = some k) (hne : blk.Number' ≠ endNumber) {c : DiskBlock}
    (hlen : c.length = diskBlockSize) : (v.read blk c).Locked locks old := by
  have hr : ∀ blk', (v.writes !! blk').isSome → (v.read blk c).reads !! blk' = v.reads !! blk' := by
    intro blk' h
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (H.writes _ h).2
    rw [TxView.lookup_read, hc']; rfl
  refine ⟨fun blk' h => ?_, fun blk' h => ?_, H.sizes, fun blk' => ?_, fun blk' c0 h => ?_⟩
  · rw [TxView.lookup_read] at h
    by_cases e : blk = blk'
    · subst e; exact ⟨by rw [hk]; rfl, hne⟩
    · rw [ite_eq_right e, Option.or_none] at h; exact H.reads _ h
  · rw [hr _ h]; exact H.writes _ h
  · rw [H.old]
    show _ = if (v.writes !! blk').isSome then _ else _
    split
    · rename_i h; rw [hr _ h]
    · rfl
  · rcases h with h | h
    · rw [TxView.lookup_read] at h
      cases h1 : v.reads !! blk' with
      | some c1 => rw [h1] at h; exact H.length blk' c0 (.inl (h1.trans h))
      | none =>
        rw [h1, Option.none_or] at h
        split at h
        · rw [← Option.some.inj h]; exact hlen
        · cases h
    · exact H.length blk' c0 (.inr h)

theorem TxView.Locked.write {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} (H : v.Locked locks old) {blk : BlockId}
    (hk : locks !! blk = some .xlock) (hne : blk.Number' ≠ endNumber) {c : DiskBlock}
    {c' : DiskBlock} (hlen : c.length = diskBlockSize) (hlen' : c'.length = diskBlockSize)
    (hc : ∀ c0, v.writes !! blk = none → v.reads !! blk = some c0 → c0 = c) :
    (v.write blk c c').Locked locks (old ∪ {[blk := c]}) := by
  have H' := H.read hk hne hlen
  have hw : ∀ blk', (v.write blk c c').writes !! blk' = if blk = blk' then some c' else v.writes !! blk' :=
    fun blk' => GMap.lookup_insert_eq_iff _ _ _ _
  refine ⟨H'.reads, fun blk' h => ?_, H.sizes, fun blk' => ?_, fun blk' c0 h => ?_⟩
  · rw [hw] at h
    split at h
    · rename_i e; subst e
      refine ⟨hk, ?_⟩
      show ((v.read blk c).reads !! blk).isSome
      rw [TxView.lookup_read, ite_eq_left rfl]; cases v.reads !! blk <;> rfl
    · exact H'.writes _ h
  · rw [hw]
    show _ = if _ then (v.read blk c).reads !! blk' else none
    simp only [GMap.lookup_union, GMap.lookup_singleton_iff, H'.old]
    show Option.or (if (v.writes !! blk').isSome then (v.read blk c).reads !! blk' else none) _ = _
    by_cases e : blk = blk'
    · subst e
      simp only [↓reduceIte, Option.isSome_some, TxView.lookup_read]
      cases h1 : v.writes !! blk with
      | some _ => simp
      | none =>
        cases h2 : v.reads !! blk with
        | none => simp
        | some c0 => simp [hc c0 h1 h2]
    · rw [ite_eq_right e, ite_eq_right e, Option.or_none]
  · rcases h with h | h
    · exact H'.length blk' c0 (.inl h)
    · rw [hw] at h
      split at h
      · rw [← Option.some.inj h]; exact hlen'
      · exact H'.length blk' c0 (.inr h)

theorem TxView.Locked.size {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} (H : v.Locked locks old) {f : GoString} {k : LockKind}
    (hk : locks !! endBlock f = some k) (n : Nat) : (v.size f n).Locked locks old := by
  refine ⟨H.reads, H.writes, fun f' h => ?_, H.old, H.length⟩
  have h : ((v.sizes.insert f n) !! f').isSome := h
  rw [GMap.lookup_insert_eq_iff] at h
  split at h
  · rename_i e; subst e; rw [hk]; rfl
  · exact H.sizes _ h

/-- The blocks of the database after a commit are those before. -/
theorem Database.Wf.commit {db : Database} (H : db.Wf) {writes : GMap BlockId DiskBlock}
    (h : ∀ blk, (writes !! blk).isSome → (db.blocks !! blk).isSome)
    (hlen : ∀ blk c, writes !! blk = some c → c.length = diskBlockSize) : (db.commit writes).Wf := by
  refine ⟨fun blk => ?_, fun blk c hc => ?_⟩
  rotate_left
  · have hc : (writes ∪ db.blocks) !! blk = some c := hc
    rw [GMap.lookup_union] at hc
    cases hw : writes !! blk with
    | none => rw [hw] at hc; exact H.length _ _ hc
    | some c' => rw [hw] at hc; exact hlen blk c (hw.trans hc)
  refine Iff.trans ?_ (H.blocks blk)
  show ((writes ∪ db.blocks) !! blk).isSome ↔ _
  rw [GMap.lookup_union]
  cases hw : writes !! blk with
  | none => rfl
  | some c => simpa using h blk (by rw [hw]; rfl)

theorem Database.Wf.append {db : Database} (H : db.Wf) {blk : BlockId}
    (h : db.sizes !! blk.Filename' = some (uint.nat blk.Number')) : (db.append blk).Wf := by
  refine ⟨fun blk' => ?_, fun blk' c hc => ?_⟩
  rotate_left
  · have hc : (db.blocks.insert blk zeroBlock) !! blk' = some c := hc
    rw [GMap.lookup_insert_eq_iff] at hc
    split at hc
    · rw [← Option.some.inj hc]; exact List.length_replicate
    · exact H.length _ _ hc
  show ((db.blocks.insert blk zeroBlock) !! blk').isSome ↔
    ∃ n, (db.sizes.insert blk.Filename' (uint.nat blk.Number' + 1)) !! blk'.Filename' = some n ∧ _
  simp only [GMap.lookup_insert_eq_iff]
  by_cases e : blk = blk'
  · subst e
    simp
  · rw [ite_eq_right e, H.blocks blk']
    by_cases ef : blk.Filename' = blk'.Filename'
    · rw [ite_eq_left ef, ← ef, h]
      have hn : uint.nat blk'.Number' ≠ uint.nat blk.Number' := fun h => e (by
        obtain ⟨f1, n1⟩ := blk; obtain ⟨f2, n2⟩ := blk'
        simp only at ef h
        rw [ef, show n1 = n2 by word])
      simp only [Option.some.injEq, exists_eq_left']
      omega
    · rw [ite_eq_right ef]

end pure

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt diskExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.iasakura.verified_simple_db.simpledb.tx.Assumptions]

/-! ## The block identifiers that transactions can lock -/

theorem isLockable_isBlockLock {γ : TxNames} {blk : BlockId} :
    ⊢ inv txN (lockableInv (GF := GF) γ) -∗ isLockable γ blk ={⊤}=∗
      ▷ isBlockLock γ.locks (lockResource γ) blk := by
  iintro #Hinv #Hblk
  imod inv_acc (E := ⊤) (N := txN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold lockableInv
  icases HI with ⟨%blks, Hauth, #Hblks⟩
  imod Hauth
  unfold isLockable
  ihave %h := ghost_map_lookup $$ Hauth Hblk
  imod HcloseI $$ [Hauth]
  · inext
    iexists blks
    iframe Hauth Hblks
  imodintro
  inext
  icases BigSepM.bigSepM_lookup_acc h $$ Hblks with ⟨⟨-, $⟩, -⟩

/-- From then on, the locks on `blk` protect `lockResource`. -/
theorem isLockable_alloc {γ : TxNames} {blk : BlockId} :
    ⊢ inv txN (lockableInv (GF := GF) γ) -∗ lockResource γ blk 1 ={⊤}=∗ isLockable γ blk := by
  iintro #Hinv HR
  imod isBlockLock_alloc γ.locks (lockResource γ) blk ⊤ $$ HR with #Hlock
  imod inv_acc (E := ⊤) (N := txN) (by simp) $$ Hinv with ⟨HI, HcloseI⟩
  unfold lockableInv
  icases HI with ⟨%blks, Hauth, #Hblks⟩
  imod Hauth
  cases h : blks !! blk with
  | some u =>
    ihave #H : ▷ isLockable γ blk $$ []
    · inext
      icases BigSepM.bigSepM_lookup_acc h $$ Hblks with ⟨⟨$, -⟩, -⟩
    imod H with #H
    imod HcloseI $$ [Hauth]
    · inext
      iexists blks
      iframe Hauth Hblks
    imodintro
    iexact H
  | none =>
    imod ghost_map_insert blk () h $$ Hauth with ⟨Hauth, Hblk⟩
    imod ghostMapElem_persist $$ Hblk with #Hblk
    imod HcloseI $$ [Hauth]
    · inext
      iexists GMap.insert blk () blks
      iframe Hauth
      iapply (BigSepM.bigSepM_insert h).2
      iframe Hblks Hlock
      unfold isLockable
      iexact Hblk
    imodintro
    unfold isLockable
    iexact Hblk

/-- What the locks protect does not depend on the names of the lock table. -/
theorem lockResource_locks (γ : TxNames) (γl : LockTableNames) :
    lockResource (GF := GF) { γ with locks := γl } = lockResource γ := rfl

/-- After `Recover`, transactions can use the blocks. -/
theorem isDatabaseBlock_alloc {γ : TxNames} {disk : GMap BlockId DiskBlock} {f : BlockId → DiskBlock → DiskBlock}
    (hne : ∀ blk, (disk !! blk).isSome → blk.Number' ≠ endNumber)
    (hlen : ∀ blk c, disk !! blk = some c → (f blk c).length = diskBlockSize) :
    ⊢ inv txN (lockableInv (GF := GF) γ) -∗
      ([∗map] blk ↦ c ∈ disk, ownContents γ.recovery blk 1 none (f blk c)) -∗
      ([∗map] blk ↦ c ∈ disk, ghostMapElem γ.blocks blk (.own 1) (f blk c)) -∗
      □ ([∗map] blk ↦ c ∈ disk, isFlushed γ.recovery.buffer blk [.initial c]) ={⊤}=∗
      [∗map] blk ↦ _c ∈ disk, isDatabaseBlock γ blk := by
  iintro #Hinv Hc He #Hfl
  ihave H : ([∗map] blk ↦ c ∈ disk, inv txN (lockableInv (GF := GF) γ) ∗
      ownContents γ.recovery blk 1 none (f blk c) ∗ ghostMapElem γ.blocks blk (.own 1) (f blk c) ∗
      isFlushed γ.recovery.buffer blk [.initial c]) $$ [Hc He]
  · rw [BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq]
    iframe Hc He Hfl
    iapply BigSepM.bigSepM_intro (P := iprop(□ inv txN (lockableInv (GF := GF) γ)))
      (fun _ => intuitionistically_elim) $$ Hinv
  iapply BigSepM.bigSepM_fupd
  iapply BigSepM.bigSepM_mono ?_ $$ H
  intro blk c hc
  have hc : disk !! blk = some c := hc
  have hne := hne blk (by rw [hc]; rfl)
  iintro ⟨#Hinv, Hc, He, #Hfl⟩
  imod isLockable_alloc (blk := blk) $$ Hinv [Hc He] with #Hl
  · unfold lockResource ownBlockPart
    rw [ite_eq_right hne]
    iexists _
    iframe Hc He
    ipureintro; exact hlen blk c hc
  imodintro
  unfold isDatabaseBlock isBlock
  iframe Hl
  isplitl
  · iexists _; iexact Hfl
  · ipureintro; exact hne

/-- After `Recover`, transactions can use the files. -/
theorem isDatabaseFile_alloc {γ : TxNames} {db : Database} (hwf : db.Wf)
    (hsize : ∀ f n, db.sizes !! f = some n → n < 2 ^ 64) :
    ⊢ inv txN (lockableInv (GF := GF) γ) -∗
      □ ([∗map] blk ↦ _c ∈ db.blocks, isDatabaseBlock γ blk) -∗
      ([∗map] f ↦ n ∈ db.sizes, ownSize γ.recovery.buffer f 1 n) -∗
      ([∗map] f ↦ n ∈ db.sizes, ghostMapElem γ.sizes f (.own 1) n) ={⊤}=∗
      [∗map] f ↦ _n ∈ db.sizes, isDatabaseFile γ f := by
  iintro #Hinv #Hblks Hn He
  ihave H : ([∗map] f ↦ n ∈ db.sizes, (inv txN (lockableInv (GF := GF) γ) ∗
      [∗map] blk ↦ _c ∈ db.blocks, isDatabaseBlock γ blk) ∗
      ownSize γ.recovery.buffer f 1 n ∗ ghostMapElem γ.sizes f (.own 1) n) $$ [Hn He]
  · rw [BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq, BigSepM.bigSepM_sep_eq]
    iframe Hn He
    isplitl
    · iapply BigSepM.bigSepM_intro (P := iprop(□ inv txN (lockableInv (GF := GF) γ)))
        (fun _ => intuitionistically_elim) $$ Hinv
    · iapply BigSepM.bigSepM_intro
        (P := iprop(□ [∗map] blk ↦ _c ∈ db.blocks, isDatabaseBlock (GF := GF) γ blk))
        (fun _ => intuitionistically_elim) $$ Hblks
  iapply BigSepM.bigSepM_fupd
  iapply BigSepM.bigSepM_mono ?_ $$ H
  intro f n hn
  have hn : db.sizes !! f = some n := hn
  have hlt := hsize f n hn
  iintro ⟨⟨#Hinv, #Hblks⟩, Hn, He⟩
  unfold isDatabaseFile
  iapply isLockable_alloc $$ Hinv
  unfold lockResource ownSizePart
  rw [ite_eq_left (show (endBlock f).Number' = endNumber from rfl)]
  iexists n
  rw [show (endBlock f).Filename' = f from rfl]
  iframe Hn He
  iapply BigSepL.bigSepL_intro
    (P := iprop(□ [∗map] blk ↦ _c ∈ db.blocks, isDatabaseBlock (GF := GF) γ blk)) ?_ $$ Hblks
  intro i k hk
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  rw [List.length_range] at hi
  have hs : (db.blocks !! fileBlock f (List.range n)[i]).isSome := (hwf.blocks _).mpr
    ⟨n, hn, by rw [List.getElem_range]; unfold fileBlock; word⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  iintro #Hblks
  icases BigSepM.bigSepM_lookup_acc hc $$ Hblks with ⟨$, -⟩

/-! ## What a transaction has with its locks -/

theorem ownPart_congr {γ : TxNames} {v v' : TxView} {blk : BlockId} {k : LockKind}
    (h1 : v'.reads !! blk = v.reads !! blk)
    (h2 : (v'.writes !! blk).isSome = (v.writes !! blk).isSome)
    (h3 : blk.Number' = endNumber → v'.sizes !! blk.Filename' = v.sizes !! blk.Filename') :
    ownPart (GF := GF) γ v' blk k = ownPart γ v blk k := by
  unfold ownPart
  by_cases h : blk.Number' = endNumber
  · rw [ite_eq_left h, ite_eq_left h, h3 h]
  · rw [ite_eq_right h, ite_eq_right h, h1, h2]

theorem ownPart_end {γ : TxNames} {v : TxView} {blk : BlockId} {k : LockKind}
    (h : blk.Number' = endNumber) :
    ownPart (GF := GF) γ v blk k = iprop(∃ n : Nat, ownSizePart γ blk.Filename' k.frac n ∗
      ⌜∀ n', v.sizes !! blk.Filename' = some n' → n' = n⌝) := by
  unfold ownPart; rw [ite_eq_left h]

theorem ownPart_changed {γ : TxNames} {v : TxView} {blk : BlockId} {k : LockKind}
    (h : blk.Number' ≠ endNumber) (hw : (v.writes !! blk).isSome) :
    ownPart (GF := GF) γ v blk k = iprop(True) := by
  unfold ownPart; rw [ite_eq_right h, ite_eq_left hw]

theorem ownPart_unchanged {γ : TxNames} {v : TxView} {blk : BlockId} {k : LockKind}
    (h : blk.Number' ≠ endNumber) (hw : v.writes !! blk = none) :
    ownPart (GF := GF) γ v blk k = iprop(∃ c : DiskBlock, ownBlockPart γ blk k.frac c ∗
      ⌜∀ c', v.reads !! blk = some c' → c' = c⌝) := by
  unfold ownPart; rw [ite_eq_right h, ite_eq_right (by rw [hw]; simp)]

/-- What the transaction has with the lock on `blk`, and what gives the rest back after a change of it. -/
theorem ownParts_change {γ : TxNames} {v : TxView} {locks : GMap BlockId LockKind} {blk : BlockId} :
    ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) ⊢
      (match locks !! blk with | none => iprop(True) | some k => ownPart γ v blk k) ∗
      ∀ (v' : TxView) (k' : LockKind),
        ⌜∀ blk' k, blk' ≠ blk → ownPart (GF := GF) γ v' blk' k = ownPart γ v blk' k⌝ -∗
        ownPart γ v' blk k' -∗ [∗map] blk ↦ k ∈ locks.insert blk k', ownPart γ v' blk k := by
  have hrest : ∀ v' k', (∀ blk' k, blk' ≠ blk → ownPart (GF := GF) γ v' blk' k = ownPart γ v blk' k) →
      ⊢ ([∗map] blk' ↦ k ∈ GMap.delete blk locks, ownPart (GF := GF) γ v blk' k) -∗
        ownPart γ v' blk k' -∗ [∗map] blk ↦ k ∈ locks.insert blk k', ownPart γ v' blk k := by
    intro v' k' h
    have hmono : ([∗map] blk' ↦ k ∈ GMap.delete blk locks, ownPart (GF := GF) γ v blk' k) ⊢
        [∗map] blk' ↦ k ∈ GMap.delete blk locks, ownPart γ v' blk' k := by
      refine BigSepM.bigSepM_mono fun {blk' k} hget => ?_
      have hne : blk' ≠ blk := by
        rintro rfl
        have : GMap.delete blk' locks !! blk' = some k := hget
        rw [GMap.lookup_delete] at this; cases this
      rw [h _ _ hne]
    iintro H1 H2
    iapply BigSepM.bigSepM_insert_delete.2
    iframe H2
    iapply hmono $$ H1
  cases hk : locks !! blk with
  | none =>
    iintro H
    isplitr
    · itrivial
    have hd : GMap.delete blk locks = locks := GMap.ext fun blk' => by
      rw [GMap.lookup_delete_iff]
      split
      · rename_i e; subst e; exact hk.symm
      · rfl
    rw [hd] at hrest
    iintro %v' %k' %h
    iapply hrest _ _ h $$ H
  | some k =>
    iintro H
    icases (BigSepM.bigSepM_delete hk).1 $$ H with ⟨$, H⟩
    iintro %v' %k' %h
    iapply hrest _ _ h $$ H

theorem ownParts_get {γ : TxNames} {v : TxView} {locks : GMap BlockId LockKind} {blk : BlockId}
    {k : LockKind} (hk : locks !! blk = some k) :
    ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) ⊢ ownPart γ v blk k ∗
      ∀ v' : TxView, ⌜∀ blk' k, blk' ≠ blk → ownPart (GF := GF) γ v' blk' k = ownPart γ v blk' k⌝ -∗
        ownPart γ v' blk k -∗ [∗map] blk ↦ k ∈ locks, ownPart γ v' blk k := by
  have h := ownParts_change (GF := GF) (γ := γ) (v := v) (locks := locks) (blk := blk)
  rw [hk] at h
  iintro H
  icases h $$ H with ⟨$, H⟩
  iintro %v' %hv'
  ispecialize H $$ %v' %k %hv'
  rw [GMap.insert_id locks blk k hk]
  iexact H

/-- The transaction gets an slock on a block identifier that it had no lock on. -/
theorem ownLocked_slock {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {blk : BlockId} (hnone : locks !! blk = none) :
    ⊢ ownLocked (GF := GF) γ v t locks old -∗ lockResource γ blk slockFrac -∗
      ownLocked γ v t (locks.insert blk .slock) old := by
  unfold ownLocked
  iintro H HR
  iNamed H
  have hl := Hlocked.insert (blk := blk) (k := .slock) fun h => by rw [hnone] at h; cases h
  iframe Hwrites Hold
  isplitl
  rotate_left
  · ipureintro; exact hl
  icases ownParts_change (blk := blk) $$ Hparts with ⟨-, H⟩
  iapply H $$ %v %(.slock) %(fun _ _ _ => rfl)
  have hr : v.reads !! blk = none := by
    cases h : v.reads !! blk with
    | none => rfl
    | some _ => have := (Hlocked.reads blk (by rw [h]; rfl)).1; rw [hnone] at this; cases this
  have hw : v.writes !! blk = none := by
    cases h : v.writes !! blk with
    | none => rfl
    | some _ => have := (Hlocked.writes blk (by rw [h]; rfl)).1; rw [hnone] at this; cases this
  unfold lockResource
  by_cases he : blk.Number' = endNumber
  · rw [ownPart_end he, ite_eq_left he]
    icases HR with ⟨%n, HR⟩
    iexists n
    rw [show LockKind.slock.frac = slockFrac from rfl]
    iframe HR
    ipureintro
    intro n' hn'
    have := Hlocked.sizes blk.Filename' (by rw [hn']; rfl)
    rw [show endBlock blk.Filename' = blk by unfold endBlock; rw [← he], hnone] at this
    cases this
  · rw [ownPart_unchanged he hw, ite_eq_right he]
    icases HR with ⟨%c, HR⟩
    iexists c
    rw [show LockKind.slock.frac = slockFrac from rfl]
    iframe HR
    ipureintro
    intro _ h; rw [hr] at h; cases h

/-- The locks do not depend on the pins. -/
theorem ownLocked_pins {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} (pins : GMap BlockId Nat) :
    ownLocked (GF := GF) γ v t locks old ⊢ ownLocked γ { v with pins := pins } t locks old := by
  have hpart : ∀ blk k, ownPart (GF := GF) γ { v with pins := pins } blk k = ownPart γ v blk k :=
    fun _ _ => ownPart_congr rfl rfl fun _ => rfl
  unfold ownLocked
  iintro H
  iNamed H
  simp only [hpart]
  iframe Hparts Hwrites Hold
  ipureintro
  exact ⟨Hlocked.reads, Hlocked.writes, Hlocked.sizes, Hlocked.old, Hlocked.length⟩

/-- What the transaction has after `ConcurrencyMgr.SLock`, if the result is `true`. -/
theorem ownLocked_afterSLock {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {blk : BlockId} {cm : Loc} :
    ⊢ ownLocked (GF := GF) γ v t locks old -∗
      (match locks !! blk with
        | none => iprop(ownConcurrencyMgr cm γ.locks (lockResource γ) (<[blk := .slock]> locks) ∗
            lockResource γ blk slockFrac)
        | some _ => ownConcurrencyMgr cm γ.locks (lockResource γ) locks) -∗
      ∃ (locks' : GMap BlockId LockKind) (k : LockKind), ⌜locks' !! blk = some k⌝ ∗
        ownConcurrencyMgr cm γ.locks (lockResource γ) locks' ∗ ownLocked γ v t locks' old := by
  iintro H Hcm
  cases hk : locks !! blk with
  | none =>
    icases Hcm with ⟨Hcm, HR⟩
    ihave H := ownLocked_slock hk $$ H HR
    iexists _, .slock
    iframe Hcm H
    ipureintro; exact GMap.lookup_insert _ _ _
  | some k =>
    iexists locks, k
    iframe Hcm H
    ipureintro; exact hk

/-- What the transaction has after `ConcurrencyMgr.XLock`, if the result is `false`. -/
theorem ownLocked_noXLock {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {blk : BlockId} {cm : Loc} :
    ⊢ ownLocked (GF := GF) γ v t locks old -∗
      (ownConcurrencyMgr cm γ.locks (lockResource γ) locks ∨
        ⌜locks !! blk = none⌝ ∗ ownConcurrencyMgr cm γ.locks (lockResource γ) (<[blk := .slock]> locks) ∗
          lockResource γ blk slockFrac) -∗
      ∃ locks' : GMap BlockId LockKind,
        ownConcurrencyMgr cm γ.locks (lockResource γ) locks' ∗ ownLocked γ v t locks' old := by
  iintro H (Hcm | ⟨%hk, Hcm, HR⟩)
  · iexists locks
    iframe Hcm H
  · ihave H := ownLocked_slock hk $$ H HR
    iexists _
    iframe Hcm H

/-- The transaction gets the xlock on `blk`. -/
theorem ownLocked_xlock {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {blk : BlockId} :
    ⊢ ownLocked (GF := GF) γ v t locks old -∗
      (match locks !! blk with
        | none => lockResource γ blk 1
        | some .slock => lockResource γ blk (restFrac 1)
        | some .xlock => iprop(True)) -∗
      ownLocked γ v t (locks.insert blk .xlock) old := by
  cases hk : locks !! blk with
  | none =>
    iintro H HR
    have h1 : ⊢ lockResource (GF := GF) γ blk 1 -∗
        lockResource γ blk (restFrac 1) ∗ lockResource γ blk slockFrac := by
      have := (LockResource.divide (R := lockResource (GF := GF) γ) blk (restFrac 1) slockFrac).1
      rw [restFrac_one] at this
      iintro H
      iapply this $$ H
    icases h1 $$ HR with ⟨HR, HR'⟩
    ihave H := ownLocked_slock hk $$ H HR'
    have hk' : (locks.insert blk .slock) !! blk = some .slock := GMap.lookup_insert _ _ _
    ihave H := xlock hk' $$ H HR
    rw [show (locks.insert blk .slock).insert blk .xlock = locks.insert blk .xlock from
      GMap.ext fun blk' => by simp only [GMap.lookup_insert_eq_iff]; split <;> rfl]
    iexact H
  | some k =>
    cases k with
    | slock => exact xlock hk
    | xlock =>
      iintro H -
      rw [GMap.insert_id locks blk .xlock hk]
      iexact H
where
  xlock {locks : GMap BlockId LockKind} (hk : locks !! blk = some .slock) :
      ⊢ ownLocked (GF := GF) γ v t locks old -∗ lockResource γ blk (restFrac 1) -∗
        ownLocked γ v t (locks.insert blk .xlock) old := by
    unfold ownLocked
    iintro H HR
    iNamed H
    have hl := Hlocked.insert (blk := blk) (k := .xlock) fun _ => rfl
    iframe Hwrites Hold
    isplitl
    rotate_left
    · ipureintro; exact hl
    have hch := ownParts_change (GF := GF) (γ := γ) (v := v) (locks := locks) (blk := blk)
    rw [hk] at hch
    icases hch $$ Hparts with ⟨Hpart, H⟩
    iapply H $$ %v %(.xlock) %(fun _ _ _ => rfl)
    have hw : v.writes !! blk = none := by
      cases h : v.writes !! blk with
      | none => rfl
      | some _ => have := (Hlocked.writes blk (by rw [h]; rfl)).1; rw [hk] at this; cases this
    unfold lockResource
    by_cases he : blk.Number' = endNumber
    · simp only [ownPart_end he, ite_eq_left he]
      icases HR with ⟨%n, HR⟩
      icases Hpart with ⟨%n', Hpart, %h⟩
      ihave %e := ownSizePart_agree $$ HR Hpart
      subst e
      iexists n
      isplitl
      · rw [show LockKind.xlock.frac = restFrac 1 + LockKind.slock.frac from restFrac_one.symm]
        iapply ownSizePart_divide.2
        iframe HR Hpart
      · ipureintro; exact h
    · simp only [ownPart_unchanged he hw, ite_eq_right he]
      icases HR with ⟨%c, HR⟩
      icases Hpart with ⟨%c', Hpart, %h⟩
      ihave %e := ownBlockPart_agree $$ HR Hpart
      subst e
      iexists c
      isplitl
      · rw [show LockKind.xlock.frac = restFrac 1 + LockKind.slock.frac from restFrac_one.symm]
        iapply ownBlockPart_divide.2
        iframe HR Hpart
      · ipureintro; exact h

/-- The transaction can read a block that it has a lock on. -/
theorem ownLocked_read {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {blk : BlockId} {k : LockKind} (hk : locks !! blk = some k)
    (hne : blk.Number' ≠ endNumber) :
    ownLocked (GF := GF) γ v t locks old ⊢ ∃ (c : DiskBlock) (q : Qp) (w : Option w64),
      ⌜v.Finds blk c⌝ ∗ ownContents γ.recovery blk q w c ∗
      (ownContents γ.recovery blk q w c -∗ ownLocked γ (v.read blk c) t locks old) := by
  unfold ownLocked
  iintro H
  iNamed H
  have hcongr : ∀ c blk' k, blk' ≠ blk →
      ownPart (GF := GF) γ (v.read blk c) blk' k = ownPart γ v blk' k := fun c blk' k h =>
    ownPart_congr (by rw [TxView.lookup_read, ite_eq_right (Ne.symm h), Option.or_none]) rfl
      fun _ => rfl
  cases hw : v.writes !! blk with
  | some c =>
    have hb : v.block blk = some c := by unfold TxView.block; rw [hw]; rfl
    have hv : v.read blk c = v := by
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (Hlocked.writes blk (by rw [hw]; rfl)).2
      have : v.reads ∪ {[blk := c]} = v.reads := GMap.ext fun blk' => by
        simp only [GMap.lookup_union, GMap.lookup_singleton_iff]
        split
        · rename_i e; subst e; rw [hc']; rfl
        · rw [Option.or_none]
      unfold TxView.read; rw [this]
    icases BigSepM.bigSepM_lookup_acc hw $$ Hwrites with ⟨Hc, Hwrites⟩
    iexists c, 1, some t
    iframe Hc
    isplitr
    · ipureintro
      exact ⟨Hlocked.length_block hb, fun c' h => (Option.some.inj (hb.symm.trans h)).symm⟩
    iintro Hc
    rw [hv]
    iframe Hparts Hold
    isplitl
    · iapply Hwrites $$ Hc
    · ipureintro; exact Hlocked
  | none =>
    have hb : v.block blk = v.reads !! blk := by unfold TxView.block; rw [hw]; rfl
    icases ownParts_get hk $$ Hparts with ⟨Hpart, Hparts⟩
    rw [ownPart_unchanged hne hw]
    icases Hpart with ⟨%c, Hpart, %h⟩
    unfold ownBlockPart
    icases Hpart with ⟨Hc, He, %hlen⟩
    iexists c, k.frac, none
    iframe Hc
    isplitr
    · ipureintro; exact ⟨hlen, by rw [hb]; exact h⟩
    iintro Hc
    isplitl [Hparts Hc He]
    · iapply Hparts $$ %(v.read blk c) %(hcongr c)
      rw [ownPart_unchanged hne (v := v.read blk c) hw]
      unfold ownBlockPart
      iexists c
      iframe Hc He
      ipureintro
      refine ⟨hlen, fun c' hc' => ?_⟩
      rw [TxView.lookup_read, ite_eq_left rfl] at hc'
      cases h2 : v.reads !! blk with
      | some c0 => rw [h2] at hc'; exact h c' (h2.trans hc')
      | none => rw [h2] at hc'; exact (Option.some.inj hc').symm
    rw [show (v.read blk c).writes = v.writes from rfl]
    iframe Hwrites Hold
    ipureintro; exact Hlocked.read hk hne hlen

/-- The transaction can change a block that it has the xlock on. -/
theorem ownLocked_write {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {blk : BlockId} (hk : locks !! blk = some .xlock)
    (hne : blk.Number' ≠ endNumber) :
    ownLocked (GF := GF) γ v t locks old ⊢ ∃ (c : DiskBlock) (w : Option w64),
      ⌜(w = none ∨ w = some t) ∧ v.Finds blk c⌝ ∗
      ownContents γ.recovery blk 1 w c ∗
      ∀ c' : DiskBlock, ⌜c'.length = diskBlockSize⌝ -∗ ownContents γ.recovery blk 1 (some t) c' -∗
        ownLocked γ (v.write blk c c') t locks (old ∪ {[blk := c]}) := by
  unfold ownLocked
  iintro H
  iNamed H
  have hcongr : ∀ c c' blk' k, blk' ≠ blk →
      ownPart (GF := GF) γ (v.write blk c c') blk' k = ownPart γ v blk' k := fun c c' blk' k h => by
    refine ownPart_congr ?_ ?_ fun _ => rfl
    · show (v.read blk c).reads !! blk' = _
      rw [TxView.lookup_read, ite_eq_right (Ne.symm h), Option.or_none]
    · show ((v.writes.insert blk c') !! blk').isSome = _
      rw [GMap.lookup_insert_eq_iff, ite_eq_right (Ne.symm h)]
  have hpart : ∀ c c' k, ownPart (GF := GF) γ (v.write blk c c') blk k = iprop(True) := fun c c' k =>
    ownPart_changed hne (by
      show ((v.writes.insert blk c') !! blk).isSome
      rw [GMap.lookup_insert]; rfl)
  icases ownParts_get hk $$ Hparts with ⟨Hpart, Hparts⟩
  cases hw : v.writes !! blk with
  | some c =>
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp (Hlocked.writes blk (by rw [hw]; rfl)).2
    have hb : v.block blk = some c := by unfold TxView.block; rw [hw]; rfl
    have hold : old ∪ {[blk := c]} = old := GMap.ext fun blk' => by
      simp only [GMap.lookup_union, GMap.lookup_singleton_iff]
      split
      · rename_i e; subst e; rw [Hlocked.old, hw, hc0]; rfl
      · rw [Option.or_none]
    icases BigSepM.bigSepM_insert_acc hw $$ Hwrites with ⟨Hc, Hwrites⟩
    iexists c, some t
    iframe Hc
    isplitr
    · ipureintro
      exact ⟨.inr rfl, Hlocked.length_block hb, fun c' h => (Option.some.inj (hb.symm.trans h)).symm⟩
    iintro %c' %hlen' Hc
    isplitl [Hparts Hpart]
    · iapply Hparts $$ %(v.write blk c c') %(hcongr c c')
      rw [hpart]
      itrivial
    isplitl [Hwrites Hc]
    · rw [show (v.write blk c c').writes = v.writes.insert blk c' from rfl]
      iapply Hwrites $$ Hc
    rw [hold]
    iframe Hold
    ipureintro
    have := Hlocked.write hk hne (Hlocked.length_block hb) hlen' fun c0 h => by rw [hw] at h; cases h
    rw [hold] at this; exact this
  | none =>
    have hb : v.block blk = v.reads !! blk := by unfold TxView.block; rw [hw]; rfl
    have hold : old !! blk = none := by rw [Hlocked.old, hw]; rfl
    rw [ownPart_unchanged hne hw, show LockKind.xlock.frac = 1 from rfl]
    icases Hpart with ⟨%c, Hpart, %h⟩
    unfold ownBlockPart
    icases Hpart with ⟨Hc, He, %hlen⟩
    iexists c, none
    iframe Hc
    isplitr
    · ipureintro; exact ⟨.inl rfl, hlen, by rw [hb]; exact h⟩
    iintro %c' %hlen' Hc
    isplitl [Hparts]
    · iapply Hparts $$ %(v.write blk c c') %(hcongr c c')
      rw [hpart]
      itrivial
    isplitl [Hwrites Hc]
    · rw [show (v.write blk c c').writes = v.writes.insert blk c' from rfl]
      iapply (BigSepM.bigSepM_insert hw).2
      iframe Hc Hwrites
    isplitl
    · rw [← GMap.insert_union_singleton_r old blk c hold]
      iapply (BigSepM.bigSepM_insert hold).2
      iframe He Hold
    · ipureintro; exact Hlocked.write hk hne hlen hlen' fun c0 _ h0 => h c0 h0

/-- The transaction can use the size of a file that it has a lock on. -/
theorem ownLocked_size {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {f : GoString} {k : LockKind}
    (hk : locks !! endBlock f = some k) :
    ownLocked (GF := GF) γ v t locks old ⊢ ∃ n : Nat,
      ⌜∀ n', v.sizes !! f = some n' → n' = n⌝ ∗ ownSizePart γ f k.frac n ∗
      ∀ n' : Nat, ownSizePart γ f k.frac n' -∗ ownLocked γ (v.size f n') t locks old := by
  unfold ownLocked
  iintro H
  iNamed H
  icases ownParts_get hk $$ Hparts with ⟨Hpart, Hparts⟩
  rw [ownPart_end (show (endBlock f).Number' = endNumber from rfl)]
  icases Hpart with ⟨%n, Hpart, %h⟩
  iexists n
  rw [show (endBlock f).Filename' = f from rfl]
  iframe Hpart
  isplitr
  · ipureintro; exact h
  iintro %n' Hpart
  isplitl [Hparts Hpart]
  · iapply Hparts $$ %(v.size f n') %?_
    · intro blk' k' hne
      refine ownPart_congr rfl rfl fun he => ?_
      show (v.sizes.insert f n') !! _ = _
      rw [GMap.lookup_insert_eq_iff, ite_eq_right]
      intro e
      refine hne ?_
      obtain ⟨f', n0⟩ := blk'
      simp only at e he
      rw [← e, he]; rfl
    · rw [ownPart_end (show (endBlock f).Number' = endNumber from rfl)]
      iexists n'
      rw [show (endBlock f).Filename' = f from rfl]
      iframe Hpart
      ipureintro
      intro n'' h
      have h : (v.sizes.insert f n') !! f = some n'' := h
      rw [GMap.lookup_insert] at h; exact (Option.some.inj h).symm
  rw [show (v.size f n').writes = v.writes from rfl]
  iframe Hwrites Hold
  ipureintro; exact Hlocked.size hk n'

/-- What the transaction has read is what the committed transactions have left. -/
theorem ownLocked_agrees' {γ : TxNames} {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {db : Database} (Hlocked : v.Locked locks old) :
    ⊢ ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) -∗
      ([∗map] blk ↦ c ∈ old, ghostMapElem γ.blocks blk (.own 1) c) -∗
      ownDatabase γ db -∗ ⌜v.Agrees db⌝ := by
  have h1 : (⊢ ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) -∗
      ([∗map] blk ↦ c ∈ old, ghostMapElem γ.blocks blk (.own 1) c) -∗ ownDatabase γ db -∗
      ⌜∀ p : BlockId × DiskBlock, v.reads !! p.1 = some p.2 → db.blocks !! p.1 = some p.2⌝) := by
    unfold ownDatabase
    iintro Hparts Hold Hdb
    iNamedSuffix Hdb "_d"
    iapply pure_forall.2
    iintro %p
    by_cases hp : v.reads !! p.1 = some p.2
    rotate_left
    · ipureintro; exact fun h => absurd h hp
    cases hw : v.writes !! p.1 with
    | some c =>
      have ho : old !! p.1 = some p.2 := by rw [Hlocked.old, hw]; exact hp
      icases BigSepM.bigSepM_lookup_acc ho $$ Hold with ⟨He, -⟩
      ihave %h := ghost_map_lookup $$ Hdb_d He
      ipureintro; exact fun _ => h
    | none =>
      obtain ⟨hl, hne⟩ := Hlocked.reads p.1 (by rw [hp]; rfl)
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hl
      icases ownParts_get hk $$ Hparts with ⟨Hpart, -⟩
      rw [ownPart_unchanged hne hw]
      unfold ownBlockPart
      icases Hpart with ⟨%c, ⟨-, He, -⟩, %hc⟩
      ihave %h := ghost_map_lookup $$ Hdb_d He
      ipureintro; exact fun _ => by rw [hc _ hp]; exact h
  have h2 : (⊢ ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) -∗
      ([∗map] blk ↦ c ∈ old, ghostMapElem γ.blocks blk (.own 1) c) -∗ ownDatabase γ db -∗
      ⌜∀ p : GoString × Nat, v.sizes !! p.1 = some p.2 → db.sizes !! p.1 = some p.2⌝) := by
    unfold ownDatabase
    iintro Hparts Hold Hdb
    iNamedSuffix Hdb "_d"
    iapply pure_forall.2
    iintro %p
    by_cases hp : v.sizes !! p.1 = some p.2
    rotate_left
    · ipureintro; exact fun h => absurd h hp
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Hlocked.sizes p.1 (by rw [hp]; rfl))
    icases ownParts_get hk $$ Hparts with ⟨Hpart, -⟩
    rw [ownPart_end (show (endBlock p.1).Number' = endNumber from rfl)]
    unfold ownSizePart
    icases Hpart with ⟨%n, ⟨-, He, -⟩, %hn⟩
    ihave %h := ghost_map_lookup $$ Hsizes_d He
    ipureintro; exact fun _ => by rw [hn _ hp]; exact h
  iintro Hparts Hold Hdb
  ihave %h1 := h1 $$ Hparts Hold Hdb
  ihave %h2 := h2 $$ Hparts Hold Hdb
  ipureintro
  exact ⟨fun blk c h => h1 (blk, c) h, fun f n h => h2 (f, n) h⟩

theorem ownLocked_agrees {γ : TxNames} {v : TxView} {t : w64} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {db : Database} :
    ⊢ ownLocked (GF := GF) γ v t locks old -∗ ownDatabase γ db -∗ ⌜v.Agrees db⌝ := by
  unfold ownLocked
  iintro H Hdb
  iNamed H
  iapply ownLocked_agrees' Hlocked $$ Hparts Hold Hdb

/-- As long as the transaction has not ended, what it has read is what the committed transactions have
left. -/
theorem ownTransaction_agrees {tx : Loc} {γ : TxNames} {t : w64} {v : TxView} {db : Database} :
    ⊢ ownTransaction (GF := GF) tx γ t v -∗ ownDatabase γ db -∗ ⌜v.Agrees db⌝ := by
  unfold ownTransaction
  iintro ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, H⟩ Hdb
  iNamed H
  iapply ownLocked_agrees $$ Hlocked Hdb

/-- A transaction that has read the size of a file can use all its blocks. -/
theorem ownTransaction_block {tx : Loc} {γ : TxNames} {t : w64} {v : TxView} {f : GoString}
    {n k : Nat} (hn : v.sizes !! f = some n) (hk : k < n) :
    ownTransaction (GF := GF) tx γ t v ⊢ isDatabaseBlock γ (fileBlock f k) := by
  unfold ownTransaction ownLocked
  iintro ⟨%fm, %bm, %rm, %cm, %bl, %dir, %logfile, %lm, %locks, %old, H⟩
  iNamed H
  iNamedSuffix Hlocked "_l"
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp (Hlocked_l.sizes f (by rw [hn]; rfl))
  icases ownParts_get hkd $$ Hparts_l with ⟨Hpart, -⟩
  rw [ownPart_end (show (endBlock f).Number' = endNumber from rfl),
    show (endBlock f).Filename' = f from rfl]
  unfold ownSizePart
  icases Hpart with ⟨%n', ⟨-, -, #Hblks⟩, %h⟩
  obtain rfl := h n hn
  have hr : (List.range n)[k]? = some k := by rw [List.getElem?_range hk]
  iapply BigSepL.bigSepL_lookup hr $$ Hblks

/-- At its end, the transaction gives back what its locks protect. `cs` is what the blocks that it has
changed hold then. -/
theorem ownLocked_release {γ : TxNames} {v : TxView} {locks : GMap BlockId LockKind}
    {old cs : GMap BlockId DiskBlock} (H : v.Locked locks old)
    (hdom : ∀ blk, (cs !! blk).isSome = (v.writes !! blk).isSome)
    (hlen : ∀ blk c, cs !! blk = some c → c.length = diskBlockSize) :
    ⊢ ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) -∗
      ([∗map] blk ↦ c ∈ cs, ownContents γ.recovery blk 1 none c) -∗
      ([∗map] blk ↦ c ∈ cs, ghostMapElem γ.blocks blk (.own 1) c) -∗
      [∗map] blk ↦ k ∈ locks, lockResource γ blk k.frac := by
  iintro Hparts Hc He
  ihave Hcs : ([∗map] blk ↦ c ∈ cs, ownBlockPart γ blk 1 c) $$ [Hc He]
  · ihave H : ([∗map] blk ↦ c ∈ cs, ownContents γ.recovery blk 1 none c ∗
        ghostMapElem γ.blocks blk (.own 1) c) $$ [Hc He]
    · rw [BigSepM.bigSepM_sep_eq]
      iframe Hc He
    iapply BigSepM.bigSepM_mono ?_ $$ H
    intro blk c hc
    unfold ownBlockPart
    iintro ⟨H1, H2⟩
    iframe H1 H2
    ipureintro; exact hlen blk c hc
  ihave Hcs : ([∗map] blk ↦ _k ∈ locks, (cs !! blk).elim iprop(True) (ownBlockPart γ blk 1)) $$ [Hcs]
  · icases (BigSepM.bigSepM_impl_strong (M := GMap BlockId) (M₂ := GMap BlockId) (m₂ := locks)
      (Ψ := fun blk (_ : LockKind) => (cs !! blk).elim iprop(True) (ownBlockPart (GF := GF) γ blk 1)))
      $$ [Hcs] with ⟨H, -⟩
    · iframe Hcs
      imodintro
      iintro %blk %k H -
      rw [show Std.PartialMap.get? (M := GMap BlockId) cs blk = cs !! blk from rfl]
      cases cs !! blk with
      | none => rw [Option.elim_none, Option.elim_none]; itrivial
      | some c => rw [Option.elim_some, Option.elim_some]; iexact H
    · iexact H
  ihave H : ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k ∗
      (cs !! blk).elim iprop(True) (ownBlockPart γ blk 1)) $$ [Hparts Hcs]
  · rw [BigSepM.bigSepM_sep_eq]
    iframe Hparts Hcs
  iapply BigSepM.bigSepM_mono (Φ := fun blk k => iprop(ownPart (GF := GF) γ v blk k ∗
    (cs !! blk).elim iprop(True) (ownBlockPart γ blk 1))) ?_ $$ H
  intro blk k hk
  have hk : locks !! blk = some k := hk
  unfold lockResource
  by_cases he : blk.Number' = endNumber
  · rw [ownPart_end he, ite_eq_left he]
    iintro ⟨⟨%n, H, -⟩, -⟩
    iexists n
    iexact H
  · rw [ite_eq_right he]
    cases hw : v.writes !! blk with
    | none =>
      rw [ownPart_unchanged he hw]
      iintro ⟨⟨%c, H, -⟩, -⟩
      iexists c
      iexact H
    | some c0 =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((hdom blk).trans (by rw [hw]; rfl))
      have hx := (H.writes blk (by rw [hw]; rfl)).1
      obtain rfl := Option.some.inj (hk.symm.trans hx)
      rw [hc, show LockKind.xlock.frac = 1 from rfl, Option.elim_some]
      iintro ⟨-, H⟩
      iexists c
      iexact H

/-- The commit of a transaction takes effect: its recovery manager is done with it. -/
theorem ownLocked_commit {γ : TxNames} {v : TxView} {locks : GMap BlockId LockKind}
    {old : GMap BlockId DiskBlock} {db : Database} (H : v.Locked locks old) (Ha : v.Agrees db) :
    ⊢ ([∗map] blk ↦ k ∈ locks, ownPart (GF := GF) γ v blk k) -∗
      ([∗map] blk ↦ c ∈ v.writes, ownContents γ.recovery blk 1 none c) -∗
      ([∗map] blk ↦ c ∈ old, ghostMapElem γ.blocks blk (.own 1) c) -∗
      ownDatabase γ db ==∗
      ownDatabase γ (db.commit v.writes) ∗ [∗map] blk ↦ k ∈ locks, lockResource γ blk k.frac := by
  have hdom : ∀ blk, (old !! blk).isSome = (v.writes !! blk).isSome := fun blk => by
    rw [H.old]
    split
    · rename_i h; rw [h]; exact (H.writes _ h).2
    · rename_i h; simpa using h
  unfold ownDatabase
  iintro Hparts Hc He Hdb
  iNamed Hdb
  imod ghost_map_update_big old v.writes (GMap.ext fun blk => by
    have := hdom blk
    unfold GMap.domSet
    rw [GMap.lookup_fmap, GMap.lookup_fmap]
    cases h1 : old !! blk <;> cases h2 : v.writes !! blk <;> simp_all) $$ Hdb He with ⟨Hdb, He⟩
  imodintro
  isplitl [Hdb Hsizes]
  · rw [show (db.commit v.writes).blocks = v.writes ∪ db.blocks from rfl,
      show (db.commit v.writes).sizes = db.sizes from rfl]
    iframe Hdb Hsizes
    ipureintro
    refine Database.Wf.commit ‹_› (fun blk h => ?_) fun blk c h => H.length blk c (.inr h)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (H.writes _ h).2
    rw [Ha.reads _ _ hc]; rfl
  · iapply ownLocked_release H (fun _ => rfl) (fun blk c h => H.length blk c (.inr h)) $$ Hparts Hc He

/-- A new transaction has no locks. -/
theorem ownLocked_empty {γ : TxNames} {t : w64} :
    ⊢ ownLocked (GF := GF) γ .empty t ∅ ∅ := by
  unfold ownLocked
  rw [show TxView.empty.writes = ∅ from rfl]
  isplitl
  · iapply BigSepM.bigSepM_empty.2; itrivial
  isplitl
  · iapply BigSepM.bigSepM_empty.2; itrivial
  isplitl
  · iapply BigSepM.bigSepM_empty.2; itrivial
  ipureintro
  exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ => rfl,
    fun _ _ h => (by rcases h with h | h <;> cases h)⟩

end steps

end github_com.iasakura.verified_simple_db.simpledb.tx

end Perennial
