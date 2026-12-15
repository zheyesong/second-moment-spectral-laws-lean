module

public import EllipticLaw.Appendix.UniformCube

/-! # Appendix A.5: an explicit smoothing weight that absorbs fourth powers of the cube radius -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open Filter

namespace EllipticLaw

def smoothingProbability (m : ℕ) (R : ℝ≥0) : ℝ≥0 :=
  (((m : ℝ≥0) + 2) * (1 + R) ^ 4)⁻¹

theorem smoothingProbability_pos (m : ℕ) (R : ℝ≥0) : 0 < smoothingProbability m R := by
  unfold smoothingProbability
  positivity

theorem smoothingProbability_le_one (m : ℕ) (R : ℝ≥0) : smoothingProbability m R ≤ 1 := by
  unfold smoothingProbability
  apply inv_le_one_of_one_le₀
  have hm : (1 : ℝ≥0) ≤ m + 2 := by linarith [show (0 : ℝ≥0) ≤ m from zero_le]
  have hR : (1 : ℝ≥0) ≤ (1 + R) ^ 4 := one_le_pow₀ (by linarith [show (0 : ℝ≥0) ≤ R from zero_le])
  simpa only [one_mul] using mul_le_mul hm hR (by positivity) (by positivity)

theorem smoothingProbability_coe (m : ℕ) (R : ℝ≥0) :
    (smoothingProbability m R : ℝ) = (((m : ℝ) + 2) * (1 + (R : ℝ)) ^ 4)⁻¹ := by
  simp only [smoothingProbability, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]

theorem smoothingProbability_radius_four_bound (m : ℕ) (R : ℝ≥0) :
    (smoothingProbability m R : ℝ) * (R : ℝ) ^ 4 ≤ 1 / ((m : ℝ) + 2) := by
  rw [smoothingProbability_coe]
  have hm : 0 < (m : ℝ) + 2 := by positivity
  have hR : 0 < 1 + (R : ℝ) := by positivity
  have hp : (R : ℝ) ^ 4 ≤ (1 + (R : ℝ)) ^ 4 := by gcongr; linarith
  apply (le_div_iff₀ hm).mpr
  have he : (((m : ℝ) + 2) * (1 + (R : ℝ)) ^ 4)⁻¹ * (R : ℝ) ^ 4 * ((m : ℝ) + 2) =
      (R : ℝ) ^ 4 / (1 + (R : ℝ)) ^ 4 := by field_simp
  rw [he]
  exact (div_le_one (by positivity)).mpr hp

theorem smoothingProbability_bound (m : ℕ) (R : ℝ≥0) :
    (smoothingProbability m R : ℝ) ≤ 1 / ((m : ℝ) + 2) := by
  rw [smoothingProbability_coe]
  have hm : 0 < (m : ℝ) + 2 := by positivity
  have hR : (1 : ℝ) ≤ (1 + (R : ℝ)) ^ 4 := one_le_pow₀ (by linarith [R.coe_nonneg])
  apply (le_div_iff₀ hm).mpr
  have he : (((m : ℝ) + 2) * (1 + (R : ℝ)) ^ 4)⁻¹ * ((m : ℝ) + 2) =
      1 / (1 + (R : ℝ)) ^ 4 := by field_simp
  rw [he]
  exact (div_le_one (by positivity)).mpr hR

theorem smoothingProbability_tendsto_zero (R : ℕ → ℝ≥0) :
    Tendsto (fun m => (smoothingProbability m (R m) : ℝ)) atTop (nhds 0) := by
  apply squeeze_zero (fun m => (smoothingProbability m (R m)).coe_nonneg)
    (fun m => smoothingProbability_bound m (R m))
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h.comp ht

theorem smoothingProbability_radius_four_tendsto_zero (R : ℕ → ℝ≥0) :
    Tendsto (fun m => (smoothingProbability m (R m) : ℝ) * (R m : ℝ) ^ 4) atTop (nhds 0) := by
  apply squeeze_zero (fun _ => by positivity) (fun m => smoothingProbability_radius_four_bound m (R m))
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h.comp ht


theorem smoothingProbability_absorbs_fourth_moments (R : ℕ → ℝ≥0) (a : ℕ → ℝ)
    {C : ℝ} (ha : ∀ m, 0 ≤ a m)
    (hbound : ∀ m, a m ≤ C * (1 + (R m : ℝ) ^ 4)) :
    Tendsto (fun m => (smoothingProbability m (R m) : ℝ) * a m) atTop (nhds 0) := by
  apply squeeze_zero (fun m => mul_nonneg (smoothingProbability m (R m)).coe_nonneg (ha m))
    (fun m => show (smoothingProbability m (R m) : ℝ) * a m ≤
      C * ((smoothingProbability m (R m) : ℝ) +
        (smoothingProbability m (R m) : ℝ) * (R m : ℝ) ^ 4) by
      have h := mul_le_mul_of_nonneg_left (hbound m) (smoothingProbability m (R m)).coe_nonneg
      nlinarith)
  have h := ((smoothingProbability_tendsto_zero R).add
    (smoothingProbability_radius_four_tendsto_zero R)).const_mul C
  simpa only [add_zero, mul_zero] using h

end EllipticLaw
