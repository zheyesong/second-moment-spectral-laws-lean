module

public import EllipticLaw.Section4.BinaryStrongConcavity
public import EllipticLaw.Section4.FiniteConditionalMarginals

/-! # The exact binary covariance–information inequality

For two indicator variables, mutual information is at least eight times
their squared covariance. The proof uses quantitative binary entropy
concavity, and includes degenerate marginals without a limiting convention.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Set

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α γ : Type*} [Fintype α] [Fintype γ]

def FiniteLaw.binaryCovariance (P : FiniteLaw α) (f g : α → Bool) : ℝ :=
  (P.map (fun a => (f a, g a))).mass (true, true) - (P.map f).mass true * (P.map g).mass true

theorem FiniteLaw.binaryCovariance_comm (P : FiniteLaw α) (f g : α → Bool) :
    P.binaryCovariance f g = P.binaryCovariance g f := by
  have he : (P.map (fun a => (f a, g a))).mass (true, true) =
      (P.map (fun a => (g a, f a))).mass (true, true) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hf : f a = true <;> by_cases hg : g a = true <;> simp [hf, hg]
  unfold FiniteLaw.binaryCovariance
  rw [he, mul_comm]

theorem FiniteLaw.binary_information_covariance_bound (P : FiniteLaw α) (f g : α → Bool) :
    8 * (P.binaryCovariance f g) ^ 2 ≤ P.mutualInformation f g := by
  let t := (P.map g).mass true
  let p₀ := ((P.condition g false).map f).mass true
  let p₁ := ((P.condition g true).map f).mass true
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨(P.map g).nonneg true, (P.map g).mass_le_one true⟩
  have hp₀ : p₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨((P.condition g false).map f).nonneg true, ((P.condition g false).map f).mass_le_one true⟩
  have hp₁ : p₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨((P.condition g true).map f).nonneg true, ((P.condition g true).map f).mass_le_one true⟩
  have hm : (1 - t) * p₀ + t * p₁ = (P.map f).mass true := by
    have hh := P.conditional_map_mass_mean f g true
    simp only [Fintype.sum_bool] at hh
    rw [(P.map g).bool_mass_false] at hh
    change t * p₁ + (1 - t) * p₀ = (P.map f).mass true at hh
    linarith
  have hcond : P.conditionalVariableEntropy f g =
      (1 - t) * Real.binEntropy p₀ + t * Real.binEntropy p₁ := by
    unfold FiniteLaw.conditionalVariableEntropy
    simp only [Fintype.sum_bool, FiniteLaw.entropy_bool]
    rw [(P.map g).bool_mass_false]
    change t * Real.binEntropy p₁ + (1 - t) * Real.binEntropy p₀ = _
    ring
  have hI : 2 * t * (1 - t) * (p₀ - p₁) ^ 2 ≤ P.mutualInformation f g := by
    have hh := binary_entropy_jensen_gap hp₀ hp₁ ht
    rw [P.mutualInformation_eq_entropy_sub_conditional, (P.map f).entropy_bool, hcond, ← hm]
    exact hh
  have hrec := P.conditional_map_mass_recover f g true true
  change t * p₁ = (P.map (fun a => (f a, g a))).mass (true, true) at hrec
  have hcov : P.binaryCovariance f g = t * (1 - t) * (p₁ - p₀) := by
    change (P.map (fun a => (f a, g a))).mass (true, true) - (P.map f).mass true * t = _
    rw [← hrec, ← hm]
    ring
  have ha : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hb : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hf : 8 * (t * (1 - t)) ^ 2 ≤ 2 * (t * (1 - t)) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  calc
    8 * (P.binaryCovariance f g) ^ 2 = 8 * (t * (1 - t)) ^ 2 * (p₀ - p₁) ^ 2 := by rw [hcov]; ring
    _ ≤ 2 * (t * (1 - t)) * (p₀ - p₁) ^ 2 := mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ ≤ _ := by simpa only [mul_assoc] using hI

theorem FiniteLaw.conditional_binary_covariance_bound [DecidableEq γ]
    (P : FiniteLaw α) (f g : α → Bool) (r : α → γ) :
    8 * (∑ c, (P.map r).mass c * ((P.condition r c).binaryCovariance f g) ^ 2) ≤
      P.conditionalMutualInformation f g r := by
  rw [FiniteLaw.conditionalMutualInformation, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have hh := mul_le_mul_of_nonneg_left ((P.condition r c).binary_information_covariance_bound f g)
    ((P.map r).nonneg c)
  simpa only [mul_left_comm, mul_assoc] using hh

end EllipticLaw.Section4
