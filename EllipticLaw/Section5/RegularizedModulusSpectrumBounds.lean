module

public import EllipticLaw.Section5.ProfileMatrixNorm
public import EllipticLaw.Section4.FockRegularization

/-! # A common compact spectral interval for the regularized squared moduli -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockDeformedMatrix_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A) :
    ‖fockDeformedMatrix S a‖ ≤ A + 2 * Real.sqrt M := by
  exact (norm_add_le _ _).trans (add_le_add (fockDiagonalMatrix_norm_bound a hA ha)
    (fockProfileMatrix_norm_bound S hS hM hRows hCols))

theorem fockRegularizedSquaredModulus_norm_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    (η : ℝ) (z : ℂ) :
    ‖fockRegularizedSquaredModulus S a η z‖ ≤ (A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2 := by
  let Y := fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z
  have hY : ‖Y‖ ≤ A + 2 * Real.sqrt M + ‖z‖ := by
    calc
      _ ≤ ‖fockDeformedMatrix S a‖ + ‖algebraMap ℂ (FockProfileMatrixAlgebra ι) z‖ := norm_sub_le _ _
      _ ≤ _ := by simpa only [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one] using
          add_le_add (fockDeformedMatrix_norm_bound S hS hM hA hRows hCols a ha) (le_refl ‖z‖)
  have hYY : ‖Y * star Y‖ ≤ (A + 2 * Real.sqrt M + ‖z‖) ^ 2 := by
    rw [CStarRing.norm_self_mul_star (x := Y)]
    nlinarith [norm_nonneg Y]
  change ‖Y * star Y + (η ^ 2) • (1 : FockProfileMatrixAlgebra ι)‖ ≤ _
  apply (norm_add_le _ _).trans
  have hη : ‖(η ^ 2) • (1 : FockProfileMatrixAlgebra ι)‖ = η ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η), norm_one, mul_one]
  rw [hη]
  exact add_le_add hYY (le_refl _)

theorem fockRegularizedSquaredModulus_spectrum_interval (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ i, (∑ j, S i j) ≤ M) (hCols : ∀ j, (∑ i, S i j) ≤ M)
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A) (η : ℝ) (z : ℂ) :
    spectrum ℝ (fockRegularizedSquaredModulus S a η z) ⊆
      Set.Icc (η ^ 2) ((A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2) := by
  intro t ht
  exact ⟨fockRegularizedSquaredModulus_spectrum_lower S a η z ht,
    (le_abs_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans
      (fockRegularizedSquaredModulus_norm_bound S hS hM hA hRows hCols a ha η z))⟩

end EllipticLaw.Section5
