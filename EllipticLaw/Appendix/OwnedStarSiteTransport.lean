module

public import EllipticLaw.Appendix.CoupledOwnedStarSampleLaw

/-! # Transfer an owned-star transport bound to the direct site coupling -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem site_logDet_transport_of_owned_bound {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) {n : ℕ} (S : Profile (Fin n)) (z : ℂ) {B : ℝ}
    (hOwned :
      let U := fun x => normalizedLogDet
        (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsRight x))) z
      let V := fun x => normalizedLogDet
        (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsLeft x))) z
      Integrable (fun x => |U x-V x|) (coupledOwnedStarMeasure C n) ∧
        (∫ x, |U x-V x| ∂coupledOwnedStarMeasure C n) ≤ B) :
    let U := fun x => normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleRight x)) z
    let V := fun x => normalizedLogDet (reciprocalMatrix P D S (coupledMatrixSampleLeft x)) z
    Integrable (fun x => |U x-V x|) (coupledMatrixSampleMeasure C n) ∧
      (∫ x, |U x-V x| ∂coupledMatrixSampleMeasure C n) ≤ B := by
  intro U V
  let g : CoupledMatrixSamples P D n → ℝ := fun x => |U x-V x|
  have hL := coupledMatrixSampleLeft_measurePreserving C n
  have hR := coupledMatrixSampleRight_measurePreserving C n
  have hUm : Measurable U := by
    exact (((reciprocalDeterminant_continuous P D S z).measurable.comp hR.measurable).norm.log).div_const _
  have hVm : Measurable V := by
    exact (((reciprocalDeterminant_continuous P D S z).measurable.comp hL.measurable).norm.log).div_const _
  have hgm : Measurable g := (hUm.sub hVm).abs
  have hMP := coupledOwnedStarsToSamples_measurePreserving C n
  have hi : Integrable (fun x => g (coupledOwnedStarsToSamples x)) (coupledOwnedStarMeasure C n) := hOwned.1
  have hb : (∫ x, g (coupledOwnedStarsToSamples x) ∂coupledOwnedStarMeasure C n) ≤ B := hOwned.2
  refine ⟨(hMP.integrable_comp hgm.aestronglyMeasurable).mp hi,?_⟩
  rwa [integral_comp_measurePreserving hMP hgm.aestronglyMeasurable] at hb

end EllipticLaw
