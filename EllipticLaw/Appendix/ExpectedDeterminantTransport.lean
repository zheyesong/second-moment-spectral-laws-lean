module

public import EllipticLaw.Appendix.SupportLawMatrixSampling

/-! # Expected normalized logarithmic potentials under the original and target laws -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem expected_determinant_transport_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (C : StarSupportCoupling P D) (A : ℝ) (hA : 0 ≤ A)
    (hd : C.pairDistance + C.diagonalDistance ≤ 1)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (C.target.starMeasure (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (n : ℕ) (hn : 0 < n) (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) (hz : z ≠ 0) :
    let Y := fun ω => normalizedLogDet (reciprocalMatrix P D S ω) z
    Integrable Y (C.target.sampleMeasure n) ∧
      |(∫ ω, Y ω ∂C.target.sampleMeasure n) - (∫ ω, Y ω ∂sampleMeasure P D n)| ≤
        (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
          (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ) := by
  intro Y
  have hm : Measurable Y :=
    ((reciprocalDeterminant_continuous P D S z).measurable.norm.log).div_const _
  have hi : Integrable Y (sampleMeasure P D n) :=
    (determinant_log_integrability_off_zero P D S hsym hz).2.div_const _
  have hL := coupledOwnedStarsLeft_sample_measurePreserving C n
  have hR := coupledOwnedStarsRight_sample_measurePreserving C n
  have hLi : Integrable (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsLeft x)))
      (coupledOwnedStarMeasure C n) := hL.integrable_comp_of_integrable hi
  have hh := determinant_transport_of_star_smallBall P D C A hA hd hSf hSg n hn S z
  have hdm : Measurable (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsRight x)) -
      Y (assembleOwnedStars P D (coupledOwnedStarsLeft x))) :=
    (hm.comp hR.measurable).sub (hm.comp hL.measurable)
  have hdi : Integrable (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsRight x)) -
      Y (assembleOwnedStars P D (coupledOwnedStarsLeft x))) (coupledOwnedStarMeasure C n) := by
    apply (integrable_norm_iff hdm.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using! hh.1
  have hRi : Integrable (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsRight x)))
      (coupledOwnedStarMeasure C n) := by
    apply (hdi.add hLi).congr
    filter_upwards [] with x
    simp only [Pi.add_apply]
    ring
  refine ⟨(hR.integrable_comp hm.aestronglyMeasurable).mp hRi, ?_⟩
  have hbound := norm_integral_le_integral_norm
    (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsRight x)) -
      Y (assembleOwnedStars P D (coupledOwnedStarsLeft x))) (μ := coupledOwnedStarMeasure C n)
  rw [integral_sub hRi hLi, integral_comp_measurePreserving hR hm.aestronglyMeasurable,
    integral_comp_measurePreserving hL hm.aestronglyMeasurable] at hbound
  simp only [Real.norm_eq_abs] at hbound
  exact hbound.trans hh.2

theorem expected_error_transport_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (C : StarSupportCoupling P D) (A : ℝ) (hA : 0 ≤ A)
    (hd : C.pairDistance + C.diagonalDistance ≤ 1)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (C.target.starMeasure (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (n : ℕ) (hn : 0 < n) (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) (hz : z ≠ 0) (u : ℝ) :
    (∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - u| ∂sampleMeasure P D n) ≤
      (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
        (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ) +
        ∫ ω, |normalizedLogDet (reciprocalMatrix P D S ω) z - u| ∂C.target.sampleMeasure n := by
  let Y := fun ω => normalizedLogDet (reciprocalMatrix P D S ω) z
  have hm : Measurable Y :=
    ((reciprocalDeterminant_continuous P D S z).measurable.norm.log).div_const _
  have hi : Integrable Y (sampleMeasure P D n) :=
    (determinant_log_integrability_off_zero P D S hsym hz).2.div_const _
  have hiR := (expected_determinant_transport_of_star_smallBall P D C A hA hd hSf hSg
    n hn S hsym z hz).1
  have hL := coupledOwnedStarsLeft_sample_measurePreserving C n
  have hR := coupledOwnedStarsRight_sample_measurePreserving C n
  have hLi := hL.integrable_comp_of_integrable hi
  have hRi := hR.integrable_comp_of_integrable hiR
  have hh := expected_error_triangle (coupledOwnedStarMeasure C n)
    (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsLeft x)))
    (fun x => Y (assembleOwnedStars P D (coupledOwnedStarsRight x))) u hLi hRi
  have herror : AEStronglyMeasurable (fun ω => |Y ω - u|) (C.target.sampleMeasure n) :=
    (hm.sub measurable_const).abs.aestronglyMeasurable
  have herrorL : AEStronglyMeasurable (fun ω => |Y ω - u|) (sampleMeasure P D n) :=
    (hm.sub measurable_const).abs.aestronglyMeasurable
  rw [integral_comp_measurePreserving hL herrorL,
    integral_comp_measurePreserving hR herror] at hh
  have hb := (determinant_transport_of_star_smallBall P D C A hA hd hSf hSg n hn S z).2
  simp_rw [abs_sub_comm] at hb
  apply hh.trans
  simpa only [add_comm] using! add_le_add_right hb
    (∫ ω, |Y ω - u| ∂C.target.sampleMeasure n)

end EllipticLaw
