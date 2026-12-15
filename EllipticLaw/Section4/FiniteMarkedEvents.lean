module

public import EllipticLaw.Section4.FiniteLawMaps

/-! # Marking components in a finite probability space -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq Ω] [DecidableEq κ]

def FiniteLaw.eventMass (P : FiniteLaw Ω) (s : Finset Ω) : ℝ := ∑ x ∈ s, P.mass x

theorem FiniteLaw.eventMass_nonneg (P : FiniteLaw Ω) (s : Finset Ω) : 0 ≤ P.eventMass s :=
  Finset.sum_nonneg (fun x _ => P.nonneg x)

theorem FiniteLaw.eventMass_mono (P : FiniteLaw Ω) {s t : Finset Ω} (h : s ⊆ t) :
    P.eventMass s ≤ P.eventMass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => P.nonneg x)

theorem FiniteLaw.eventMass_univ (P : FiniteLaw Ω) : P.eventMass Finset.univ = 1 := P.total

def featureSubsetEvent (f : Ω → Finset κ) (M : Finset κ) : Finset Ω :=
  Finset.univ.filter (fun x => M ⊆ f x)

theorem prod_one_add_eq_sum_subsets (s : Finset κ) (v : κ → ℝ) :
    (∏ c ∈ s, (1 + v c)) = ∑ M : Finset κ, if M ⊆ s then ∏ c ∈ M, v c else 0 := by
  classical
  rw [Finset.prod_one_add, ← Finset.sum_filter]
  congr 1
  ext M
  simp

theorem finite_feature_marking_expansion (P : FiniteLaw Ω) (f : Ω → Finset κ) (v : κ → ℝ) :
    (∑ x, P.mass x * ∏ c ∈ f x, (1 + v c)) =
      ∑ M : Finset κ, P.eventMass (featureSubsetEvent f M) * ∏ c ∈ M, v c := by
  classical
  simp_rw [prod_one_add_eq_sum_subsets, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M _
  unfold FiniteLaw.eventMass featureSubsetEvent
  rw [Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem finite_feature_marking_product_bound (P : FiniteLaw Ω) (f : Ω → Finset κ)
    (v w : κ → ℝ) (hv : ∀ c, 0 ≤ v c) {A : ℝ}
    (hEvent : ∀ M : Finset κ, P.eventMass (featureSubsetEvent f M) ≤ A * ∏ c ∈ M, w c) :
    (∑ x, P.mass x * ∏ c ∈ f x, (1 + v c)) ≤ A * ∏ c, (1 + v c * w c) := by
  classical
  rw [finite_feature_marking_expansion, prod_one_add_eq_sum_subsets Finset.univ, Finset.mul_sum]
  simp only [Finset.subset_univ, ite_true, Finset.prod_mul_distrib]
  apply Finset.sum_le_sum
  intro M _
  have hp : 0 ≤ ∏ c ∈ M, v c := Finset.prod_nonneg (fun c _ => hv c)
  calc
    _ ≤ (A * ∏ c ∈ M, w c) * ∏ c ∈ M, v c := mul_le_mul_of_nonneg_right (hEvent M) hp
    _ = _ := by ring

theorem finite_feature_marking_exponential_bound (P : FiniteLaw Ω) (f : Ω → Finset κ)
    (v w : κ → ℝ) (hv : ∀ c, 0 ≤ v c) (hw : ∀ c, 0 ≤ w c) {A : ℝ} (hA : 0 ≤ A)
    (hEvent : ∀ M : Finset κ, P.eventMass (featureSubsetEvent f M) ≤ A * ∏ c ∈ M, w c) :
    (∑ x, P.mass x * ∏ c ∈ f x, (1 + v c)) ≤ A * Real.exp (∑ c, v c * w c) := by
  apply (finite_feature_marking_product_bound P f v w hv hEvent).trans
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun c _ => add_nonneg zero_le_one (mul_nonneg (hv c) (hw c)))
    (fun c _ => by simpa only [add_comm] using Real.add_one_le_exp (v c * w c))

end EllipticLaw.Section4
