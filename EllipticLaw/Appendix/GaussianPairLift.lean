module

public import EllipticLaw.Appendix.GaussianPairRawMoments
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Transport of the actual Gaussian pair moments to faithful four-dimensional coordinates -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussianPairSplit_measurePreserving :
    MeasurePreserving gaussianPairSplit gaussianPairCoordinateLaw gaussianRawMeasure := by
  let e := gaussianPairSplit.toHomeomorph.toMeasurableEquiv
  have hb : MeasurePreserving e.symm gaussianRawMeasure gaussianPairCoordinateLaw :=
    ⟨e.symm.measurable, rfl⟩
  exact MeasurePreserving.symm e.symm hb

theorem gaussianPairU_eq_raw (x : Coordinates 4) :
    gaussianPairU x = gaussianRawU (gaussianPairSplit x) := rfl

theorem gaussianPairV_eq_raw (tau : ℂ) (x : Coordinates 4) :
    gaussianPairV tau x = gaussianRawV tau (gaussianPairSplit x) := rfl

theorem gaussianPairU_memLp : MemLp gaussianPairU 2 gaussianPairCoordinateLaw :=
  gaussianRawU_memLp.comp_measurePreserving gaussianPairSplit_measurePreserving

theorem gaussianPairV_memLp (tau : ℂ) : MemLp (gaussianPairV tau) 2 gaussianPairCoordinateLaw :=
  (gaussianRawV_memLp tau).comp_measurePreserving gaussianPairSplit_measurePreserving

theorem gaussianPairUV_memLp (tau : ℂ) :
    MemLp (fun x => gaussianPairU x * gaussianPairV tau x) 2 gaussianPairCoordinateLaw :=
  (gaussianRawUV_memLp tau).comp_measurePreserving gaussianPairSplit_measurePreserving

theorem gaussianPairU_mean : (∫ x, gaussianPairU x ∂gaussianPairCoordinateLaw) = 0 := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    (gaussianRawU_memLp.integrable (by norm_num)).aestronglyMeasurable).trans gaussianRawU_mean

theorem gaussianPairV_mean (tau : ℂ) : (∫ x, gaussianPairV tau x ∂gaussianPairCoordinateLaw) = 0 := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    ((gaussianRawV_memLp tau).integrable (by norm_num)).aestronglyMeasurable).trans (gaussianRawV_mean tau)

theorem gaussianPairU_secondMoment : (∫ x, ‖gaussianPairU x‖ ^ 2 ∂gaussianPairCoordinateLaw) = 1 := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    (memLp_norm_square_integrable gaussianRawU_memLp).aestronglyMeasurable).trans gaussianRawU_secondMoment

theorem gaussianPairV_secondMoment {tau : ℂ} (ht : ‖tau‖ < 1) :
    (∫ x, ‖gaussianPairV tau x‖ ^ 2 ∂gaussianPairCoordinateLaw) = 1 := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    (memLp_norm_square_integrable (gaussianRawV_memLp tau)).aestronglyMeasurable).trans
      (gaussianRawV_secondMoment ht)

theorem gaussianPairUV_mean (tau : ℂ) :
    (∫ x, gaussianPairU x * gaussianPairV tau x ∂gaussianPairCoordinateLaw) = tau := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    ((gaussianRawUV_memLp tau).integrable (by norm_num)).aestronglyMeasurable).trans (gaussianRawUV_mean tau)

theorem gaussianPairU_conjV_mean (tau : ℂ) :
    (∫ x, gaussianPairU x * conj (gaussianPairV tau x) ∂gaussianPairCoordinateLaw) = 0 := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    (complex_gram_integrable gaussianRawU_memLp (gaussianRawV_memLp tau)).aestronglyMeasurable).trans
      (gaussianRawU_conjV_mean tau)

theorem gaussianPairUV_secondMoment {tau : ℂ} (ht : ‖tau‖ < 1) :
    (∫ x, ‖gaussianPairU x * gaussianPairV tau x‖ ^ 2 ∂gaussianPairCoordinateLaw) = 1 + ‖tau‖ ^ 2 := by
  exact (integral_comp_measurePreserving gaussianPairSplit_measurePreserving
    (memLp_norm_square_integrable (gaussianRawUV_memLp tau)).aestronglyMeasurable).trans
      (gaussianRawUV_secondMoment ht)

end EllipticLaw
