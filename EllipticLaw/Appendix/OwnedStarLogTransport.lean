module

public import EllipticLaw.Appendix.StarLogTransport
public import EllipticLaw.Appendix.NormalizedNegativeLog
public import EllipticLaw.Appendix.OwnedStarSampling
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # Integrable actual one-star transport from the two explicit A.3 estimates -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem star_log_transport_integrable_of_smallBall (P : PairLaw) (D : DiagonalLaw)
    (C : StarSupportCoupling P D) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) (hc : c ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    (hSf : HasPowerSmallBall (starMeasure P D ι)
      (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : HasPowerSmallBall (C.target.starMeasure ι)
      (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48)) :
    Integrable (fun x => |Real.log ‖starPolynomialEval P D c (coupledStarLeft x)‖ -
      Real.log ‖starPolynomialEval P D c (coupledStarRight x)‖|) (coupledStarMeasure C ι) := by
  have hM := starPaperM_pos P D c hc
  have hm : Measurable (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) :=
    (starPolynomialEval_continuous P D c).measurable.div_const _
  have hleft := normalized_smallBall_log_integrable (coupledStarMeasure C ι)
    (coupledStarLeft_polynomial_measurable P D C c) (coupledStarLeft_polynomial_memLp P D C c)
    hA (by norm_num : (0 : ℝ) < 1 / 48) hM
    (hSf.comp_measurePreserving hm (coupledStarLeft_measurePreserving C ι))
  have hright := normalized_smallBall_log_integrable (coupledStarMeasure C ι)
    (coupledStarRight_polynomial_measurable P D C c) (coupledStarRight_polynomial_memLp P D C c)
    hA (by norm_num : (0 : ℝ) < 1 / 48) hM
    (hSg.comp_measurePreserving hm (coupledStarRight_measurePreserving C ι))
  exact (hleft.sub hright).abs

theorem ownedStar_log_transport_of_smallBall (P : PairLaw) (D : DiagonalLaw)
    (C : StarSupportCoupling P D) (A : ℝ) (hA : 0 ≤ A)
    (hd : C.pairDistance + C.diagonalDistance ≤ 1)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (C.target.starMeasure (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (n : ℕ) (S : Profile (Fin n)) (i : Fin n) (z : ℂ) (x : IndependentStars P D n) :
    let F := fun y => Real.log ‖characteristicDeterminant
      (reciprocalMatrix P D S (assembleOwnedStars P D y)) z‖
    Integrable (fun y => |F (Function.update x i (coupledStarRight y)) -
      F (Function.update x i (coupledStarLeft y))|) (coupledStarMeasure C (Fin n)) ∧
    (∫ y, |F (Function.update x i (coupledStarRight y)) -
      F (Function.update x i (coupledStarLeft y))| ∂coupledStarMeasure C (Fin n)) ≤
      (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
        (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ) := by
  intro F
  obtain ⟨c, hc⟩ := characteristicDeterminant_ownedStar_representation P D S i z
    (assembleOwnedStars P D x)
  have hrep (y : StarCoordinates P D (Fin n)) :
      F (Function.update x i y) = Real.log ‖starPolynomialEval P D c y‖ := by
    dsimp only [F]
    rw [assembleOwnedStars_update, hc]
  simp_rw [hrep, abs_sub_comm]
  by_cases hzero : c = 0
  · subst c
    simp only [starPolynomialEval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero,
      Real.log_zero, sub_self, abs_zero, integral_zero]
    refine ⟨integrable_const 0, ?_⟩
    exact mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hA))
      (Real.rpow_nonneg (add_nonneg C.pairDistance_nonneg C.diagonalDistance_nonneg) _)
  · exact ⟨star_log_transport_integrable_of_smallBall P D C c hzero hA (hSf n c hzero) (hSg n c hzero),
      star_log_transport_of_smallBall P D C c hzero hA hd (hSf n c hzero) (hSg n c hzero)⟩

end EllipticLaw
