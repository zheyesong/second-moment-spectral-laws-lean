module

public import EllipticLaw.Section5.SymmetricPlaneTreePerturbation

/-! # Passing fixed rooted plane-tree limits across vanishing averaged perturbations -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem markedPlaneWeight_difference_tendsto (S T : GeneralProfileSequence)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M)
    (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
    (hDiff : Tendsto (fun n => averageProfileDifference (S.S n) (T.S n)) atTop (nhds 0))
    (t : MarkedPlaneTree) :
    Tendsto (fun n => markedPlaneWeight t (S.S n) (a n) - markedPlaneWeight t (T.S n) (a n))
      atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := hDiff.const_mul (markedPlaneStabilityConstant M A t)
  rw [mul_zero] at hh
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => markedPlaneWeight_stability (S.S n) (T.S n) (S.nonneg n) (T.nonneg n)
      hM hA (hRowsS n) (hRowsT n) (hColsT n) (a n) (ha n) t) hh

theorem markedPlaneWeight_limit_transfer (S T : GeneralProfileSequence)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ n i, (∑ j, S.S n i j) ≤ M) (hRowsT : ∀ n i, (∑ j, T.S n i j) ≤ M)
    (hColsT : ∀ n j, (∑ i, T.S n i j) ≤ M)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (ha : ∀ n i, ‖a n i‖ ≤ A)
    (hDiff : Tendsto (fun n => averageProfileDifference (S.S n) (T.S n)) atTop (nhds 0))
    (t : MarkedPlaneTree) {c : ℂ}
    (hLimit : Tendsto (fun n => markedPlaneWeight t (S.S n) (a n)) atTop (nhds c)) :
    Tendsto (fun n => markedPlaneWeight t (T.S n) (a n)) atTop (nhds c) := by
  have hh := hLimit.sub (markedPlaneWeight_difference_tendsto S T hM hA hRowsS hRowsT hColsT a ha hDiff t)
  simp only [sub_sub_cancel, sub_zero] at hh
  exact hh

end EllipticLaw.Section5
