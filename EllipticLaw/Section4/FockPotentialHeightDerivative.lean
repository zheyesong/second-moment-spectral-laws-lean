module

public import EllipticLaw.Section4.FockGreenSquaredModulus
public import EllipticLaw.Section4.FockTraceLogDerivative
public import EllipticLaw.Section4.CFCLogInfinityBounds

/-! # The concrete trace-log height derivative in vector Dyson coordinates -/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
open Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockDeformedMatrix_scalar_shift (S : Profile ι) (a : ι → ℂ) (z : ℂ) :
    fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z =
      fockDeformedMatrix S (fun i => a i - z) := by
  apply CStarMatrix.ext
  intro i j
  change ((if i = j then algebraMap ℂ (FockProfileAlgebra ι) (a i) else 0) +
    (Real.sqrt (S i j) : ℂ) • fockCircularGenerator (i,j)) -
      (if i = j then algebraMap ℂ (FockProfileAlgebra ι) z else 0) =
    (if i = j then algebraMap ℂ (FockProfileAlgebra ι) (a i - z) else 0) +
      (Real.sqrt (S i j) : ℂ) • fockCircularGenerator (i,j)
  by_cases h : i = j <;> simp only [h, ite_true, ite_false, map_sub] <;> abel

theorem fockRegularizedSquaredModulus_shift (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) :
    fockRegularizedSquaredModulus S a η z =
      fockDeformedMatrix S (fun i => a i - z) * star (fockDeformedMatrix S (fun i => a i - z)) + (η^2) • 1 := by
  simp only [fockRegularizedSquaredModulus, fockDeformedMatrix_scalar_shift]

theorem fockSquaredModulusInverse_trace_eq_dyson (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    η * (fockNormalizedMatrixTrace (Ring.inverse (fockRegularizedSquaredModulus S a η z))).re =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (canonicalPositiveDysonSolution S (fun j => Complex.normSq (a j - z)) hS
          (fun j => Complex.normSq_nonneg _) hη).u i := by
  rw [fockRegularizedSquaredModulus_shift, fockNormalizedMatrixTrace, matrixTraceState_apply]
  have hn : (Fintype.card ι : ℂ)⁻¹ = ((Fintype.card ι : ℝ)⁻¹ : ℂ) := by simp
  rw [hn]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact fockSquaredModulusInverse_diagonal_eq_canonical S hS (fun j => a j - z) hη i

theorem fockRegularizedLogPotential_hasDerivAt_dyson (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun y : ℝ => fockRegularizedLogPotential S a y z)
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (canonicalPositiveDysonSolution S (fun j => Complex.normSq (a j - z)) hS
          (fun j => Complex.normSq_nonneg _) hη).u i) η := by
  rw [← fockSquaredModulusInverse_trace_eq_dyson S hS a z hη]
  exact fockRegularizedLogPotential_hasDerivAt S a z hη

theorem fockRegularizedLogPotential_height_normalization (S : Profile ι) (a : ι → ℂ) (z : ℂ)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop atTop) :
    Tendsto (fun n => fockRegularizedLogPotential S a (η n) z - Real.log (η n)) atTop (nhds 0) := by
  let Y := fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z
  have h := cfc_log_square_shift_height_normalization
    (A := FockProfileMatrixAlgebra ι)
    (fockPositiveMatrixTrace : FockProfileMatrixAlgebra ι →P[ℂ] ℂ) fockPositiveMatrixTrace_one
    (mul_star_self_nonneg Y) η hη hlim
  change Tendsto (fun n => (fockPositiveMatrixTrace
    (cfc Real.log (Y * star Y + ((η n)^2) • (1 : FockProfileMatrixAlgebra ι)))).re / 2 -
      Real.log (η n)) atTop (nhds 0)
  simpa only [Algebra.algebraMap_eq_smul_one] using h

end EllipticLaw.Section4
