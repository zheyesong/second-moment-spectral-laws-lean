module

public import EllipticLaw.Section4.ZeroMeasureDistance
public import EllipticLaw.Appendix.SmoothedTestPotential
public import EllipticLaw.Appendix.CompactDiskCutoff

/-! # Uniform Lipschitz bounds for compact tests and disk smoothing -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem compactDiskCutoff_lipschitz (T : ℝ) : LipschitzWith 1 (compactDiskCutoff T) := by
  have hh : LipschitzWith 1 (fun z : ℂ => T + 1 - ‖z‖) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      rw [Real.dist_eq]
      have he : (T + 1 - ‖x‖) - (T + 1 - ‖y‖) = -(‖x‖ - ‖y‖) := by ring
      rw [he, abs_neg]
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using! abs_norm_sub_norm_le x y)
  exact (hh.const_min 1).const_max 0

theorem truncated_boundedLipschitzTest_bound (T : ℝ) (f : BoundedLipschitzTest ℂ) (z : ℂ) :
    |f.1 z * compactDiskCutoff T z| ≤ 1 := by
  have hf : |f.1 z| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using! (f.1.norm_coe_le_norm z).trans f.2.1
  rw [abs_mul, abs_of_nonneg (compactDiskCutoff_nonneg T z)]
  exact (mul_le_mul_of_nonneg_right hf (compactDiskCutoff_nonneg T z)).trans
    (by simpa using compactDiskCutoff_le_one T z)

theorem truncated_boundedLipschitzTest_lipschitz (T : ℝ) (f : BoundedLipschitzTest ℂ) :
    LipschitzWith 2 (fun z => f.1 z * compactDiskCutoff T z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hf : |f.1 y| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using! (f.1.norm_coe_le_norm y).trans f.2.1
  have hχ : |compactDiskCutoff T x| ≤ 1 := by
    rw [abs_of_nonneg (compactDiskCutoff_nonneg T x)]
    exact compactDiskCutoff_le_one T x
  have hdf : |f.1 x - f.1 y| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using! f.2.2.dist_le_mul x y
  have hdχ : |compactDiskCutoff T x - compactDiskCutoff T y| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using! (compactDiskCutoff_lipschitz T).dist_le_mul x y
  rw [Real.dist_eq]
  have he : f.1 x * compactDiskCutoff T x - f.1 y * compactDiskCutoff T y =
      (f.1 x - f.1 y) * compactDiskCutoff T x + f.1 y * (compactDiskCutoff T x - compactDiskCutoff T y) := by ring
  rw [he]
  have hh := abs_add_le ((f.1 x - f.1 y) * compactDiskCutoff T x)
    (f.1 y * (compactDiskCutoff T x - compactDiskCutoff T y))
  simp only [abs_mul] at hh
  have h₁ := mul_le_mul hdf hχ (abs_nonneg _) (dist_nonneg : 0 ≤ dist x y)
  have h₂ := mul_le_mul hf hdχ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  norm_num only [NNReal.coe_ofNat] at *
  nlinarith

theorem diskKernelSmoothTest_lipschitz_error {R : ℝ} (hR : 0 < R)
    {K : NNReal} (f : ℂ → ℝ) (hf : LipschitzWith K f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (w : ℂ) :
    |diskKernelSmoothTest R f w - f w| ≤ 2 * (K : ℝ) * R := by
  apply diskKernelSmoothTest_error_le hR (show R < 2 * R by linarith) f hf.continuous hM
  intro x y hxy
  have hh := hf.dist_le_mul x y
  rw [Real.dist_eq] at hh
  have hb := mul_le_mul_of_nonneg_left hxy.le (NNReal.coe_nonneg K)
  nlinarith

end EllipticLaw.Section4
