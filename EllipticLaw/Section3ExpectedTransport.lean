module

public import EllipticLaw.Section3SiteTransport

/-! # Expected logarithmic potentials under the direct matrix coupling

A nonzero determinant polynomial gives source log integrability. The proved
coupled absolute difference then gives target log integrability and the expected
potential comparison, at every such shift including eligible zero shifts.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem expected_logDet_transport_from_site (P : PairLaw) (D : DiagonalLaw)
    (C : StarSupportCoupling P D) {n : ℕ} (S : Profile (Fin n)) (z : ℂ)
    (hi : Integrable (fun w => normalizedLogDet (reciprocalMatrix P D S w) z) (sampleMeasure P D n))
    {B : ℝ}
    (hdi : Integrable (fun x => |normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleRight x)) z-
      normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleLeft x)) z|) (coupledMatrixSampleMeasure C n))
    (hb : (∫ x, |normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleRight x)) z-
      normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleLeft x)) z|
        ∂coupledMatrixSampleMeasure C n) ≤ B) :
    let Y := fun w => normalizedLogDet (reciprocalMatrix P D S w) z
    Integrable Y (C.target.sampleMeasure n) ∧
      |(∫ w, Y w ∂C.target.sampleMeasure n)-(∫ w, Y w ∂sampleMeasure P D n)| ≤ B := by
  intro Y
  have hm : Measurable Y := ((reciprocalDeterminant_continuous P D S z).measurable.norm.log).div_const _
  have hL := coupledMatrixSampleLeft_measurePreserving C n
  have hR := coupledMatrixSampleRight_measurePreserving C n
  have hLi : Integrable (fun x => Y (coupledMatrixSampleLeft x)) (coupledMatrixSampleMeasure C n) :=
    hL.integrable_comp_of_integrable hi
  have hdm : Measurable (fun x => Y (coupledMatrixSampleRight x)-Y (coupledMatrixSampleLeft x)) :=
    (hm.comp hR.measurable).sub (hm.comp hL.measurable)
  have hdiff : Integrable (fun x => Y (coupledMatrixSampleRight x)-Y (coupledMatrixSampleLeft x))
      (coupledMatrixSampleMeasure C n) := by
    apply (integrable_norm_iff hdm.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using! hdi
  have hRi : Integrable (fun x => Y (coupledMatrixSampleRight x)) (coupledMatrixSampleMeasure C n) := by
    apply (hdiff.add hLi).congr
    exact ae_of_all _ (fun _ => by simp only [Pi.add_apply]; ring)
  refine ⟨(hR.integrable_comp hm.aestronglyMeasurable).mp hRi,?_⟩
  have hh := norm_integral_le_integral_norm
    (fun x => Y (coupledMatrixSampleRight x)-Y (coupledMatrixSampleLeft x))
      (μ := coupledMatrixSampleMeasure C n)
  rw [integral_sub hRi hLi,integral_comp_measurePreserving hR hm.aestronglyMeasurable,
    integral_comp_measurePreserving hL hm.aestronglyMeasurable] at hh
  simp only [Real.norm_eq_abs] at hh
  exact hh.trans hb

theorem uniform_envelope_expected_logDet_transport (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (hOriginal : HasStarLawEnvelope (originalStarSupportLaw P D) B0 M) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : StarSupportCoupling P D,
      HasStarLawEnvelope C.target B0 M → C.pairDistance+C.diagonalDistance ≤ 1 →
      ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)), (∀ i j, S i j=S j i) → ∀ z : ℂ,
        (fun w => characteristicDeterminant (reciprocalMatrix P D S w) z) ≠ 0 →
        let Y := fun w => normalizedLogDet (reciprocalMatrix P D S w) z
        Integrable Y (C.target.sampleMeasure n) ∧
          |(∫ w, Y w ∂C.target.sampleMeasure n)-(∫ w, Y w ∂sampleMeasure P D n)| ≤
            K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := by
  obtain ⟨K,hK,hTransport⟩ := uniform_envelope_site_determinant_transport P D B0 hM hOriginal
  refine ⟨K,hK,?_⟩
  intro C hC hd n hn S hsym z hne
  have hi := (determinant_log_integrability_of_nonzero P D S hsym z hne).2.div_const (n:ℝ)
  have hh := hTransport C hC hd n hn S z
  exact expected_logDet_transport_from_site P D C S z
    (by simpa only [normalizedLogDet,Fintype.card_fin] using! hi) hh.1 hh.2

end EllipticLaw
