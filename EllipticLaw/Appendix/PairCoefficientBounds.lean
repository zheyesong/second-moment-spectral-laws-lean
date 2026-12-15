module

public import EllipticLaw.Appendix.CoefficientEnergy

/-! # Appendix A.3: two-sided one-pair second-moment bounds for the actual law -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.localCoefficient_secondMoment_bounds (P : PairLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : PairLocalCoefficients P,
      localCoefficientEnergy a ≤ C * (∫ x, ‖pairLocalFunction P a x‖ ^ 2 ∂P.law) ∧
      (∫ x, ‖pairLocalFunction P a x‖ ^ 2 ∂P.law) ≤ C * localCoefficientEnergy a := by
  obtain ⟨K, _hK, hanti⟩ :=
    (pairLocalLpMap P).injective_iff_antilipschitz.mp (pairLocalLpMap_injective P)
  let T := (pairLocalLpMap P).toContinuousLinearMap
  let C := max ((P.dim + 1 : ℝ) * (K : ℝ) ^ 2) (‖T‖ ^ 2) + 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro a
    have hlow : ‖a‖ ≤ (K : ℝ) * ‖pairLocalLpMap P a‖ := by
      simpa only [map_zero, dist_zero_right] using hanti.le_mul_dist a 0
    have hupp : ‖pairLocalLpMap P a‖ ≤ ‖T‖ * ‖a‖ := T.le_opNorm a
    have hlow_sq : ‖a‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖pairLocalLpMap P a‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg a) hlow 2
    have hupp_sq : ‖pairLocalLpMap P a‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖a‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (pairLocalLpMap P a)) hupp 2
    have hCa : (P.dim + 1 : ℝ) * (K : ℝ) ^ 2 ≤ C := by
      dsimp [C]
      linarith [le_max_left ((P.dim + 1 : ℝ) * (K : ℝ) ^ 2) (‖T‖ ^ 2)]
    have hCb : ‖T‖ ^ 2 ≤ C := by
      dsimp [C]
      linarith [le_max_right ((P.dim + 1 : ℝ) * (K : ℝ) ^ 2) (‖T‖ ^ 2)]
    rw [← pairLocalLpMap_norm_sq P a]
    constructor
    · calc
        localCoefficientEnergy a ≤ (P.dim + 1 : ℝ) * ‖a‖ ^ 2 := localCoefficientEnergy_le_norm_sq a
        _ ≤ (P.dim + 1 : ℝ) * ((K : ℝ) ^ 2 * ‖pairLocalLpMap P a‖ ^ 2) := by gcongr
        _ ≤ C * ‖pairLocalLpMap P a‖ ^ 2 := by nlinarith [sq_nonneg ‖pairLocalLpMap P a‖]
    · calc
        ‖pairLocalLpMap P a‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖a‖ ^ 2 := hupp_sq
        _ ≤ ‖T‖ ^ 2 * localCoefficientEnergy a := by
          exact mul_le_mul_of_nonneg_left (norm_sq_le_localCoefficientEnergy a) (sq_nonneg _)
        _ ≤ C * localCoefficientEnergy a :=
          mul_le_mul_of_nonneg_right hCb (localCoefficientEnergy_nonneg a)

end EllipticLaw
