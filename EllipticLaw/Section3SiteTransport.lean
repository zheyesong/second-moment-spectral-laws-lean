module

public import EllipticLaw.Section3UniformTransport
public import EllipticLaw.Appendix.CoupledOwnedStarSampleLaw

/-! # Proposition 3.6 on the direct independent-site matrix coupling -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_envelope_site_determinant_transport (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (hOriginal : HasStarLawEnvelope (originalStarSupportLaw P D) B M) :
    ∃ K : ℝ, 0 < K ∧ ∀ C : StarSupportCoupling P D,
      HasStarLawEnvelope C.target B M → C.pairDistance+C.diagonalDistance ≤ 1 →
      ∀ (n : ℕ), 0 < n → ∀ (S : Profile (Fin n)) (z : ℂ),
        let U := fun x => normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleRight x)) z
        let V := fun x => normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleLeft x)) z
        Integrable (fun x => |U x-V x|) (coupledMatrixSampleMeasure C n) ∧
          (∫ x, |U x-V x| ∂coupledMatrixSampleMeasure C n) ≤
            K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := by
  obtain ⟨K,hK,hTransport⟩ := uniform_envelope_determinant_transport P D B hM hOriginal
  refine ⟨K,hK,?_⟩
  intro C hC hd n hn S z U V
  let g : CoupledMatrixSamples P D n → ℝ := fun x => |U x-V x|
  have hL := coupledMatrixSampleLeft_measurePreserving C n
  have hR := coupledMatrixSampleRight_measurePreserving C n
  have hUm : Measurable U := by
    exact (((reciprocalDeterminant_continuous P D S z).measurable.comp hR.measurable).norm.log).div_const _
  have hVm : Measurable V := by
    exact (((reciprocalDeterminant_continuous P D S z).measurable.comp hL.measurable).norm.log).div_const _
  have hgm : Measurable g := (hUm.sub hVm).abs
  have hh := hTransport C hC hd n hn S z
  have hMP := coupledOwnedStarsToSamples_measurePreserving C n
  have hi : Integrable (fun x => g (coupledOwnedStarsToSamples x)) (coupledOwnedStarMeasure C n) := hh.1
  have hb : (∫ x, g (coupledOwnedStarsToSamples x) ∂coupledOwnedStarMeasure C n) ≤
      K*(C.pairDistance+C.diagonalDistance)^(1/49:ℝ) := hh.2
  refine ⟨(hMP.integrable_comp hgm.aestronglyMeasurable).mp hi,?_⟩
  rwa [integral_comp_measurePreserving hMP hgm.aestronglyMeasurable] at hb

end EllipticLaw
