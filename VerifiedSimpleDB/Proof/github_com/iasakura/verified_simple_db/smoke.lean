/-
Proofs of the smoke-test package `smoke` (smoke/smoke.go): checks that the
goose → Lean pipeline of this repository works end to end.
-/
module

public import VerifiedSimpleDB.GeneratedProof.github_com.iasakura.verified_simple_db.smoke

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

namespace github_com.iasakura.verified_simple_db.smoke

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : smoke.Assumptions]

local notation "pkg" => pkg_id.github_com.iasakura.verified_simple_db.smoke

/-- The package imports nothing and has no package-level state. -/
instance isPkgInit_inst : IsPkgInit (IProp GF) pkg :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg :=
  build_get_is_pkg_init_wf

/-- `func Max(a, b uint64) uint64` -/
theorem wp_Max (a b : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg }}
      (App (App (Val (@! Max)) (Val #a)) (Val #b))
    {{ (r : w64), RET #r; ⌜r = if uint.Z a < uint.Z b then b else a⌝ }} := by
  wp_start
  wp_auto
  wp_if_destruct
  · wp_end
  · wp_end

/-- `func Swap(p, q *uint64)` -/
theorem wp_Swap (p q : Loc) (x y : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg ∗ p ↦ x ∗ q ↦ y }}
      (App (App (Val (@! Swap)) (Val #p)) (Val #q))
    {{ RET #(); p ↦ y ∗ q ↦ x }} := by
  wp_start as ⟨Hp, Hq⟩
  wp_auto
  wp_end

end proof

end github_com.iasakura.verified_simple_db.smoke

end Perennial
