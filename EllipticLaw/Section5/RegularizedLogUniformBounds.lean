module

public import EllipticLaw.Section5.RegularizedModulusSpectrumBounds
public import EllipticLaw.Section5.CFCTraceApproximation

/-! # Uniform local bounds on the actual regularized logarithms -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem abs_log_le_endpoint_sum {l u x : ℝ} (hl : 0 < l) (hlx : l ≤ x) (hxu : x ≤ u) :
    |Real.log x| ≤ |Real.log l| + |Real.log u| := by
  have hx : 0 < x := hl.trans_le hlx
  have hLow := Real.log_le_log hl hlx
  have hUp := Real.log_le_log hx hxu
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log l), abs_nonneg (Real.log u)]
  · linarith [le_abs_self (Real.log u), abs_nonneg (Real.log l)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockRegularizedLogPotential_abs_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    {η : ℝ} (hη : 0 < η) (z : ℂ) :
    |fockRegularizedLogPotential S a η z| ≤
      (|Real.log (η ^ 2)| + |Real.log ((A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2)|) / 2 := by
  let C := |Real.log (η ^ 2)| + |Real.log ((A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2)|
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hNorm : ‖cfc Real.log (fockRegularizedSquaredModulus S a η z)‖ ≤ C := by
    apply norm_cfc_le hC
    intro t ht
    have hI := fockRegularizedSquaredModulus_spectrum_interval S hS hM hA hRows hCols a ha η z ht
    exact abs_log_le_endpoint_sum (sq_pos_of_pos hη) hI.1 hI.2
  have hTrace := (fockNormalizedMatrixTrace : FockProfileMatrixAlgebra ι →L[ℂ] ℂ).le_opNorm
    (cfc Real.log (fockRegularizedSquaredModulus S a η z))
  rw [fockNormalizedMatrixTrace_norm_one, one_mul] at hTrace
  have hRe := (Complex.abs_re_le_norm _).trans (hTrace.trans hNorm)
  change |(fockNormalizedMatrixTrace (cfc Real.log (fockRegularizedSquaredModulus S a η z))).re / 2| ≤ C / 2
  simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    div_le_div_of_nonneg_right hRe (by norm_num : (0 : ℝ) ≤ 2)

theorem fockRegularizedLogPotential_uniform_disk_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hRows : ∀ i, (∑ j, S i j) ≤ M)
    (hCols : ∀ j, (∑ i, S i j) ≤ M) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A)
    {η : ℝ} (hη : 0 < η) (R : ℝ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    |fockRegularizedLogPotential S a η z| ≤
      (|Real.log (η ^ 2)| + |Real.log ((A + 2 * Real.sqrt M + max R 0) ^ 2 + η ^ 2)|) / 2 := by
  let B := (A + 2 * Real.sqrt M + max R 0) ^ 2 + η ^ 2
  let C := |Real.log (η ^ 2)| + |Real.log B|
  have hzR : ‖z‖ ≤ max R 0 := by
    have hz' : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact hz'.trans (le_max_left _ _)
  have hUpper : (A + 2 * Real.sqrt M + ‖z‖) ^ 2 + η ^ 2 ≤ B := by
    dsimp [B]
    nlinarith [norm_nonneg z, Real.sqrt_nonneg M, le_max_right R 0]
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hNorm : ‖cfc Real.log (fockRegularizedSquaredModulus S a η z)‖ ≤ C := by
    apply norm_cfc_le hC
    intro t ht
    have hI := fockRegularizedSquaredModulus_spectrum_interval S hS hM hA hRows hCols a ha η z ht
    exact abs_log_le_endpoint_sum (sq_pos_of_pos hη) hI.1 (hI.2.trans hUpper)
  have hTrace := (fockNormalizedMatrixTrace : FockProfileMatrixAlgebra ι →L[ℂ] ℂ).le_opNorm
    (cfc Real.log (fockRegularizedSquaredModulus S a η z))
  rw [fockNormalizedMatrixTrace_norm_one, one_mul] at hTrace
  have hRe := (Complex.abs_re_le_norm _).trans (hTrace.trans hNorm)
  change |(fockNormalizedMatrixTrace (cfc Real.log (fockRegularizedSquaredModulus S a η z))).re / 2| ≤ C / 2
  simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    div_le_div_of_nonneg_right hRe (by norm_num : (0 : ℝ) ≤ 2)

end EllipticLaw.Section5
