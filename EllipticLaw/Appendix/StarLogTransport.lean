module

public import EllipticLaw.Appendix.LogTransportNormalization
public import EllipticLaw.Appendix.CoupledStarIntegrability

/-! # Appendix A.4: conditional one-star logarithmic transport, with A.3 isolated explicitly -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasPowerSmallBall.comp_measurePreserving {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ξ → ℂ} {C a : ℝ} (h : HasPowerSmallBall ν f C a) (hf : Measurable f)
    {T : Ω → Ξ} (hT : MeasurePreserving T μ ν) :
    HasPowerSmallBall μ (fun x => f (T x)) C a := by
  intro t ht ht1
  have hset : MeasurableSet {x | ‖f x‖ ≤ t} := measurableSet_le hf.norm measurable_const
  have hh := h t ht ht1
  rw [← hT.map_eq, Measure.map_apply hT.measurable hset] at hh
  exact hh

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

def starPaperM (c : StarFeatureIndex ι P.dim D.dim → ℂ) : ℝ := Real.sqrt (starPaperMSq P D c)

theorem starPaperM_sq (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperM P D c ^ 2 = starPaperMSq P D c := Real.sq_sqrt (starPaperMSq_nonneg P D c)

theorem starPaperM_pos (c : StarFeatureIndex ι P.dim D.dim → ℂ) (hc : c ≠ 0) : 0 < starPaperM P D c := by
  apply Real.sqrt_pos.mpr
  apply lt_of_le_of_ne (starPaperMSq_nonneg P D c)
  intro hz
  exact hc ((starPaperMSq_eq_zero_iff P D c).mp hz.symm)

theorem starPaperBSq_le_M_sq (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperBSq P D c ≤ starPaperM P D c ^ 2 := by
  rw [starPaperM_sq, starPaperMSq_eq_constant_add_BSq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- All ingredients of the one-star log replacement except the two A.3 small-ball estimates
are proved here. The hypotheses are estimates under the actual original and target star laws. -/
theorem star_log_transport_of_smallBall (C : StarSupportCoupling P D)
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) (hc : c ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) (hd1 : C.pairDistance + C.diagonalDistance ≤ 1)
    (hSf : HasPowerSmallBall (starMeasure P D ι)
      (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : HasPowerSmallBall (C.target.starMeasure ι)
      (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48)) :
    (∫ x, |Real.log ‖starPolynomialEval P D c (coupledStarLeft x)‖ -
      Real.log ‖starPolynomialEval P D c (coupledStarRight x)‖| ∂coupledStarMeasure C ι) ≤
      (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
        (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ) := by
  have hM := starPaperM_pos P D c hc
  have hK := starTransportSquareConstant_pos P D
  have hm : Measurable (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) :=
    (starPolynomialEval_continuous P D c).measurable.div_const _
  have hSleft := hSf.comp_measurePreserving hm (coupledStarLeft_measurePreserving C ι)
  have hSright := hSg.comp_measurePreserving hm (coupledStarRight_measurePreserving C ι)
  have herror : (∫ x, ‖starPolynomialEval P D c (coupledStarLeft x) -
      starPolynomialEval P D c (coupledStarRight x)‖ ^ 2 ∂coupledStarMeasure C ι) ≤
      (Real.sqrt (starTransportSquareConstant P D)) ^ 2 *
        (C.pairDistance + C.diagonalDistance) ^ 2 * starPaperM P D c ^ 2 := by
    rw [Real.sq_sqrt hK.le]
    exact (coupledStar_error_distance_bound C c).trans
      (mul_le_mul_of_nonneg_left (starPaperBSq_le_M_sq P D c)
        (mul_nonneg hK.le (sq_nonneg _)))
  exact normalized_log_transport_one_forty_nine_bound
    (coupledStarLeft_polynomial_measurable P D C c) (coupledStarRight_polynomial_measurable P D C c)
    (coupledStarLeft_polynomial_memLp P D C c) (coupledStarRight_polynomial_memLp P D C c)
    hA (Real.sqrt_nonneg _) (add_nonneg C.pairDistance_nonneg C.diagonalDistance_nonneg)
    hd1 hM hSleft hSright herror

end EllipticLaw
