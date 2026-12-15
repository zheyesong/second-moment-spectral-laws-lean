module

public import EllipticLaw.Appendix.SubsetAtoms

/-! # Appendix A.2: entropy estimates for sampled subsets of nearly fixed size -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

variable {ι : Type*} [Fintype ι]

def binaryEntropy (p : ℝ) : ℝ := -p * Real.log p - (1 - p) * Real.log (1 - p)

theorem subsetSampling_atom_pos (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (ω : ι → Bool) : 0 < (subsetSamplingMeasure p).real {ω} := by
  rw [subsetSampling_atom]
  exact mul_pos (pow_pos hp₀ _) (pow_pos (sub_pos.mpr hp₁) _)

theorem log_subsetSampling_atom (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (ω : ι → Bool) :
    Real.log ((subsetSamplingMeasure p).real {ω}) =
      -(Fintype.card ι : ℝ) * binaryEntropy p +
        ((sampledSubset ω).card - (Fintype.card ι : ℝ) * p) * (Real.log p - Real.log (1 - p)) := by
  rw [subsetSampling_atom, Real.log_mul (pow_ne_zero _ hp₀.ne')
    (pow_ne_zero _ (sub_pos.mpr hp₁).ne'), Real.log_pow, Real.log_pow,
    Nat.cast_sub (Finset.card_le_univ _)]
  unfold binaryEntropy
  ring

theorem log_subsetSampling_atom_error_bound [Nonempty ι]
    (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (ω : ι → Bool) {δ : ℝ}
    (hsize : |((sampledSubset ω).card : ℝ) / Fintype.card ι - (p : ℝ)| ≤ δ) :
    |Real.log ((subsetSamplingMeasure p).real {ω}) + (Fintype.card ι : ℝ) * binaryEntropy p| ≤
      (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)| := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have herr : ((sampledSubset ω).card : ℝ) - (Fintype.card ι : ℝ) * p =
      (Fintype.card ι : ℝ) * (((sampledSubset ω).card : ℝ) / Fintype.card ι - (p : ℝ)) := by
    field_simp
  rw [log_subsetSampling_atom p hp₀ hp₁]
  have hcancel : -(Fintype.card ι : ℝ) * binaryEntropy p +
      ((sampledSubset ω).card - (Fintype.card ι : ℝ) * p) * (Real.log p - Real.log (1 - p)) +
      (Fintype.card ι : ℝ) * binaryEntropy p =
      ((sampledSubset ω).card - (Fintype.card ι : ℝ) * p) * (Real.log p - Real.log (1 - p)) := by ring
  rw [hcancel, herr, abs_mul, abs_mul, abs_of_pos hn]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hn.le) (abs_nonneg _)

theorem subsetSampling_atom_upper [Nonempty ι]
    (p : unitInterval) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (ω : ι → Bool) {δ : ℝ}
    (hsize : |((sampledSubset ω).card : ℝ) / Fintype.card ι - (p : ℝ)| ≤ δ) :
    (subsetSamplingMeasure p).real {ω} ≤
      Real.exp (-(Fintype.card ι : ℝ) * binaryEntropy p +
        (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)|) := by
  have h := (abs_le.mp (log_subsetSampling_atom_error_bound p hp₀ hp₁ ω hsize)).2
  have hlog : Real.log ((subsetSamplingMeasure p).real {ω}) ≤
      -(Fintype.card ι : ℝ) * binaryEntropy p +
        (Fintype.card ι : ℝ) * δ * |Real.log p - Real.log (1 - p)| := by linarith
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (subsetSampling_atom_pos p hp₀ hp₁ ω)] at he

end EllipticLaw
