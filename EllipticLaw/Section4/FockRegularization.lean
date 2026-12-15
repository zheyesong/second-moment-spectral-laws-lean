module

public import EllipticLaw.Section4.FockMatrixModel
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Positivity and the spectral gap of the actual regularized operator

The logarithm is applied on a spectrum bounded below by eta squared. These
facts concern the concrete operator CFC expression, not the finite Dyson formula.
-/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockRegularizedSquaredModulus_selfAdjoint (S : Profile ι) (a : ι → ℂ)
    (η : ℝ) (z : ℂ) : IsSelfAdjoint (fockRegularizedSquaredModulus S a η z) := by
  let Y : FockProfileMatrixAlgebra ι := fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z
  change IsSelfAdjoint (Y * star Y + (η^2) • (1 : FockProfileMatrixAlgebra ι))
  rw [← Algebra.algebraMap_eq_smul_one]
  have h1 : IsSelfAdjoint (Y * star Y) := IsSelfAdjoint.mul_star_self Y
  have h2 : IsSelfAdjoint (algebraMap ℝ (FockProfileMatrixAlgebra ι) (η^2)) :=
    (IsSelfAdjoint.all (η^2)).algebraMap (FockProfileMatrixAlgebra ι)
  exact IsSelfAdjoint.add (R := FockProfileMatrixAlgebra ι) h1 h2

theorem fockRegularizedSquaredModulus_ge_scalar (S : Profile ι) (a : ι → ℂ)
    (η : ℝ) (z : ℂ) :
    algebraMap ℝ (FockProfileMatrixAlgebra ι) (η^2) ≤ fockRegularizedSquaredModulus S a η z := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact le_add_of_nonneg_left (mul_star_self_nonneg _)

theorem fockRegularizedSquaredModulus_strictlyPositive (S : Profile ι) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (z : ℂ) : IsStrictlyPositive (fockRegularizedSquaredModulus S a η z) := by
  unfold fockRegularizedSquaredModulus
  have hScalar : IsStrictlyPositive ((η^2) • (1 : FockProfileMatrixAlgebra ι)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply IsStrictlyPositive.iff_of_unital.mpr
    constructor
    · have hs : IsSelfAdjoint (algebraMap ℝ (FockProfileMatrixAlgebra ι) η) :=
        (IsSelfAdjoint.all η).algebraMap (FockProfileMatrixAlgebra ι)
      calc
        0 ≤ star (algebraMap ℝ (FockProfileMatrixAlgebra ι) η) * algebraMap ℝ (FockProfileMatrixAlgebra ι) η :=
          star_mul_self_nonneg _
        _ = algebraMap ℝ (FockProfileMatrixAlgebra ι) (η^2) := by rw [hs.star_eq, map_pow, pow_two]
    · exact (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hη.ne')).map (algebraMap ℝ (FockProfileMatrixAlgebra ι))
  exact IsStrictlyPositive.nonneg_add (mul_star_self_nonneg _) hScalar

theorem fockRegularizedSquaredModulus_isUnit (S : Profile ι) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (z : ℂ) : IsUnit (fockRegularizedSquaredModulus S a η z) :=
  (fockRegularizedSquaredModulus_strictlyPositive S a hη z).isUnit

theorem fockRegularizedSquaredModulus_spectrum_lower (S : Profile ι) (a : ι → ℂ)
    (η : ℝ) (z : ℂ) {t : ℝ} (ht : t ∈ spectrum ℝ (fockRegularizedSquaredModulus S a η z)) : η^2 ≤ t := by
  exact (algebraMap_le_iff_le_spectrum (R := ℝ) (fockRegularizedSquaredModulus_selfAdjoint S a η z)).mp
    (fockRegularizedSquaredModulus_ge_scalar S a η z) t ht

theorem fockRegularizedSquaredModulus_log_continuousOn (S : Profile ι) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) (z : ℂ) :
    ContinuousOn Real.log (spectrum ℝ (fockRegularizedSquaredModulus S a η z)) := by
  exact continuousOn_id.log (fun t ht =>
    (lt_of_lt_of_le (sq_pos_of_pos hη) (fockRegularizedSquaredModulus_spectrum_lower S a η z ht)).ne')

end EllipticLaw.Section4
