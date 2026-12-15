module

public import EllipticLaw.Appendix.CircularGaussianLaw

/-! # Independent circular Gaussian coordinates for the reference elliptic pair -/

@[expose] public section

noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem euclidean_finAdd_volume_preserving (n m : ℕ) :
    MeasurePreserving (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)) volume volume := by
  let e := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := n) (n := m)).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin m => ℝ))
  exact (WithLp.volume_preserving_ofLp (Coordinates n) (Coordinates m)).comp e.measurePreserving

def gaussianPairSplit : Coordinates 4 ≃L[ℝ] (Coordinates 2 × Coordinates 2) :=
  EuclideanSpace.finAddEquivProd (n := 2) (m := 2)

def gaussianPairCoordinateLaw : Measure (Coordinates 4) :=
  Measure.map gaussianPairSplit.symm (circularGaussianLaw.prod circularGaussianLaw)

instance gaussianPairCoordinateLaw_probability : IsProbabilityMeasure gaussianPairCoordinateLaw := by
  unfold gaussianPairCoordinateLaw
  exact (Measure.isProbabilityMeasure_map_iff gaussianPairSplit.symm.continuous.measurable.aemeasurable).mpr inferInstance

theorem gaussianPairCoordinateLaw_bounded_density :
    ∃ D : ℝ≥0, gaussianPairCoordinateLaw ≤ (D : ℝ≥0∞) • volume := by
  obtain ⟨B, hB⟩ := gaussianCoordinateLaw_bounded_density 2 (1 / 2) (by norm_num)
  change circularGaussianLaw ≤ (B : ℝ≥0∞) • volume at hB
  have hp := Measure.prod_mono hB hB
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hp
  have hvol : Measure.map gaussianPairSplit.symm
      ((volume : Measure (Coordinates 2)).prod (volume : Measure (Coordinates 2))) = volume := by
    exact (MeasurePreserving.symm gaussianPairSplit.toHomeomorph.toMeasurableEquiv
      (euclidean_finAdd_volume_preserving 2 2)).map_eq
  have hh := Measure.map_mono hp gaussianPairSplit.symm.continuous.measurable
  rw [Measure.map_smul _ gaussianPairSplit.symm.continuous.measurable.aemeasurable, hvol] at hh
  refine ⟨B * B, ?_⟩
  simpa only [gaussianPairCoordinateLaw, ENNReal.coe_mul] using hh

def gaussianPairU : Coordinates 4 →ₗ[ℝ] ℂ :=
  circularGaussianLabel.comp ((LinearMap.fst ℝ (Coordinates 2) (Coordinates 2)).comp gaussianPairSplit.toLinearMap)

def gaussianPairZ : Coordinates 4 →ₗ[ℝ] ℂ :=
  circularGaussianLabel.comp ((LinearMap.snd ℝ (Coordinates 2) (Coordinates 2)).comp gaussianPairSplit.toLinearMap)

def gaussianResidualScale (tau : ℂ) : ℝ := Real.sqrt (1 - ‖tau‖ ^ 2)

def gaussianPairV (tau : ℂ) : Coordinates 4 →ₗ[ℝ] ℂ :=
  tau • (Complex.conjCLE.toLinearMap.comp gaussianPairU) + (gaussianResidualScale tau : ℂ) • gaussianPairZ

theorem gaussianResidualScale_pos {tau : ℂ} (ht : ‖tau‖ < 1) : 0 < gaussianResidualScale tau := by
  apply Real.sqrt_pos.mpr
  nlinarith [norm_nonneg tau]

theorem gaussianResidualScale_sq {tau : ℂ} (ht : ‖tau‖ < 1) :
    gaussianResidualScale tau ^ 2 = 1 - ‖tau‖ ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [norm_nonneg tau]

theorem gaussianPairU_split_symm (p : Coordinates 2 × Coordinates 2) :
    gaussianPairU (gaussianPairSplit.symm p) = circularGaussianLabel p.1 := by
  simp [gaussianPairU]

theorem gaussianPairZ_split_symm (p : Coordinates 2 × Coordinates 2) :
    gaussianPairZ (gaussianPairSplit.symm p) = circularGaussianLabel p.2 := by
  simp [gaussianPairZ]

theorem gaussianPairV_apply (tau : ℂ) (x : Coordinates 4) :
    gaussianPairV tau x = tau * conj (gaussianPairU x) + (gaussianResidualScale tau : ℂ) * gaussianPairZ x := by
  simp [gaussianPairV]

theorem gaussianPair_faithful {tau : ℂ} (ht : ‖tau‖ < 1) :
    Function.Injective (fun x => (gaussianPairU x, gaussianPairV tau x)) := by
  intro x y h
  have hu := congrArg Prod.fst h
  have hv := congrArg Prod.snd h
  change gaussianPairU x = gaussianPairU y at hu
  change gaussianPairV tau x = gaussianPairV tau y at hv
  have hz : gaussianPairZ x = gaussianPairZ y := by
    rw [gaussianPairV_apply, gaussianPairV_apply, hu] at hv
    have hh := add_left_cancel hv
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (gaussianResidualScale_pos ht).ne') hh
  apply gaussianPairSplit.injective
  apply Prod.ext
  · apply circularGaussianLabel_faithful
    exact hu
  · apply circularGaussianLabel_faithful
    exact hz

end EllipticLaw
