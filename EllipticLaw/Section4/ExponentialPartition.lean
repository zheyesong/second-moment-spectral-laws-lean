module

public import EllipticLaw.Section4.RadialPressureUniqueness

/-! # A finite exponential partition and its exact Gibbs variational principle -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I]

def exponentialWeights (c k : I → ℝ) (t : ℝ) (i : I) : ℝ := c i * Real.exp (k i * t)

def exponentialLogPartition (c k : I → ℝ) (t : ℝ) : ℝ :=
  Real.log (weightTotal (exponentialWeights c k t))

theorem exponentialWeights_nonneg {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) (k : I → ℝ) (t : ℝ) :
    ∀ i, 0 ≤ exponentialWeights c k t i := fun i => mul_nonneg (hc i) (Real.exp_pos _).le

theorem exponentialWeights_total_pos {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hPos : ∃ i, 0 < c i) (k : I → ℝ) (t : ℝ) :
    0 < weightTotal (exponentialWeights c k t) := by
  obtain ⟨i, hi⟩ := hPos
  exact (mul_pos hi (Real.exp_pos _)).trans_le
    (Finset.single_le_sum (fun j _ => exponentialWeights_nonneg hc k t j) (Finset.mem_univ i))

def exponentialGibbsLaw (c k : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hPos : ∃ i, 0 < c i) (t : ℝ) :
    FiniteLaw I := normalizedWeightLaw (exponentialWeights c k t)
      (exponentialWeights_nonneg hc k t) (exponentialWeights_total_pos hc hPos k t)

def exponentialEnergy (P : FiniteLaw I) (c k : I → ℝ) (t : ℝ) : ℝ :=
  (∑ i, P.mass i * (Real.log (c i) + k i * t)) + P.entropy

theorem exponentialEnergy_eq_weight_energy (P : FiniteLaw I) (c k : I → ℝ) (t : ℝ)
    (hs : ∀ i, c i = 0 → P.mass i = 0) :
    exponentialEnergy P c k t = (∑ i, P.mass i * Real.log (exponentialWeights c k t i)) + P.entropy := by
  unfold exponentialEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c i = 0
  · rw [hs i hi]; ring
  · rw [exponentialWeights, Real.log_mul hi (Real.exp_pos _).ne', Real.log_exp]

theorem exponentialEnergy_le_logPartition (P : FiniteLaw I) {c : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hPos : ∃ i, 0 < c i) (k : I → ℝ) (t : ℝ)
    (hs : ∀ i, c i = 0 → P.mass i = 0) : exponentialEnergy P c k t ≤ exponentialLogPartition c k t := by
  have hZero (i : I) (hi : exponentialWeights c k t i = 0) : P.mass i = 0 :=
    hs i ((mul_eq_zero.mp hi).resolve_right (Real.exp_pos _).ne')
  have hh := supported_log_sum_upper P.mass (exponentialWeights c k t) P.nonneg
    (exponentialWeights_nonneg hc k t) hZero (exponentialWeights_total_pos hc hPos k t) le_rfl
  rw [exponentialEnergy_eq_weight_energy P c k t hs]
  simpa only [P.total, Real.log_one, mul_zero, add_zero, one_mul,
    FiniteLaw.entropy, exponentialLogPartition, sub_eq_add_neg] using! hh

theorem exponentialGibbsLaw_supported (c k : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hPos : ∃ i, 0 < c i)
    (t : ℝ) (i : I) (hi : c i = 0) : (exponentialGibbsLaw c k hc hPos t).mass i = 0 := by
  simp only [exponentialGibbsLaw, normalizedWeightLaw, exponentialWeights, hi, zero_mul, zero_div]

theorem exponentialGibbsLaw_energy (c k : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hPos : ∃ i, 0 < c i) (t : ℝ) :
    exponentialEnergy (exponentialGibbsLaw c k hc hPos t) c k t = exponentialLogPartition c k t := by
  rw [exponentialEnergy_eq_weight_energy _ c k t (exponentialGibbsLaw_supported c k hc hPos t)]
  exact gibbs_weight_entropy_identity (exponentialWeights c k t) (exponentialWeights_nonneg hc k t)
    (exponentialWeights_total_pos hc hPos k t)

theorem exponentialEnergy_affine (P : FiniteLaw I) (c k : I → ℝ) (x y a b : ℝ) (hab : a + b = 1) :
    exponentialEnergy P c k (a * x + b * y) = a * exponentialEnergy P c k x + b * exponentialEnergy P c k y := by
  unfold exponentialEnergy
  have he (i : I) : P.mass i * (Real.log (c i) + k i * (a * x + b * y)) =
      a * (P.mass i * (Real.log (c i) + k i * x)) + b * (P.mass i * (Real.log (c i) + k i * y)) := by
    linear_combination -(P.mass i * Real.log (c i)) * hab
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination -P.entropy * hab

end EllipticLaw.Section4
