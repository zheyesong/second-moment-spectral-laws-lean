module

public import EllipticLaw.Appendix.StarCentering
public import EllipticLaw.Appendix.StarPaperScale

/-! # Appendix A.3: centering, variance, and the nonconstant coefficient scale -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

universe u

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def removeStarConstant (c : StarFeatureIndex ι P.dim D.dim → ℂ) : StarFeatureIndex ι P.dim D.dim → ℂ :=
  c - Pi.single .constant (c .constant)

theorem removeStarConstant_constant (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    removeStarConstant P D c .constant = 0 := by
  simp [removeStarConstant]

theorem starPolynomial_removeConstant (c : StarFeatureIndex ι P.dim D.dim → ℂ)
    (ω : StarCoordinates P D ι) :
    starPolynomialEval P D (removeStarConstant P D c) ω = starPolynomialEval P D c ω - c .constant := by
  simp only [starPolynomialEval, removeStarConstant, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp [Pi.single_apply, starFeatureValue]

theorem starPaperBSq_removeConstant (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperBSq P D (removeStarConstant P D c) = starPaperBSq P D c := by
  simp [starPaperBSq, removeStarConstant, coefficientEnergy, starCrossCoefficients]

theorem starPaperMSq_removeConstant (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperMSq P D (removeStarConstant P D c) = starPaperBSq P D c := by
  rw [starPaperMSq_eq_constant_add_BSq, removeStarConstant_constant, norm_zero,
    zero_pow two_ne_zero, zero_add, starPaperBSq_removeConstant]

omit [Fintype ι] [LinearOrder ι] in
/-- The actual centered star variance is comparable to `B^2`, uniformly in star size. -/
theorem starPolynomial_paper_variance_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ),
      starPaperBSq P D c ≤ C * (∫ ω, ‖starPolynomialEval P D c ω - c .constant‖ ^ 2 ∂starMeasure P D ι) ∧
      (∫ ω, ‖starPolynomialEval P D c ω - c .constant‖ ^ 2 ∂starMeasure P D ι) ≤ C * starPaperBSq P D c := by
  obtain ⟨C, hC, hb⟩ := starPolynomial_paper_secondMoment_bounds.{u} P D
  refine ⟨C, hC, fun ι _ _ c => ?_⟩
  have h := hb ι (removeStarConstant P D c)
  simpa only [starPaperMSq_removeConstant, starPolynomial_removeConstant] using h

theorem starPaperMSq_eq_zero_iff (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperMSq P D c = 0 ↔ c = 0 := by
  constructor
  · intro hzero
    have he := (starPaperMSq_energy_bounds P D c).1
    have hlo : 0 < min 1 P.productMatrixEnergy := lt_min zero_lt_one P.productMatrixEnergy_pos
    have hn := norm_sq_le_coefficientEnergy c
    have he0 : coefficientEnergy c = 0 := by
      have hnonneg := coefficientEnergy_nonneg c
      nlinarith
    have hnorm : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
    exact norm_eq_zero.mp hnorm
  · intro hz
    subst c
    simp [starPaperMSq]

theorem starPolynomial_zero_ae_iff (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPolynomialEval P D c =ᵐ[starMeasure P D ι] 0 ↔ c = 0 := by
  constructor
  · intro ha
    obtain ⟨C, _hC, hb⟩ := starPolynomial_paper_secondMoment_bounds P D
    have hi : (∫ ω, ‖starPolynomialEval P D c ω‖ ^ 2 ∂starMeasure P D ι) = 0 := by
      calc
        _ = ∫ _ : StarCoordinates P D ι, (0 : ℝ) ∂starMeasure P D ι := by
          apply integral_congr_ae
          filter_upwards [ha] with ω hω
          simp [hω]
        _ = 0 := integral_zero _ _
    apply (starPaperMSq_eq_zero_iff P D c).mp
    exact le_antisymm (by simpa only [hi, mul_zero] using (hb ι c).1) (starPaperMSq_nonneg P D c)
  · intro hc
    subst c
    apply ae_of_all
    intro ω
    simp [starPolynomialEval]

theorem starPolynomialMap_injective : Function.Injective (starPolynomialMap P D (ι := ι)) := by
  intro c b hcb
  have hzero : starPolynomialEval P D (c - b) =ᵐ[starMeasure P D ι] 0 := by
    apply ae_of_all
    intro ω
    have h := congrArg (fun f : StarCoordinates P D ι → ℂ => f ω) hcb
    change starPolynomialMap P D (c - b) ω = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((starPolynomial_zero_ae_iff P D (c - b)).mp hzero)

end EllipticLaw
