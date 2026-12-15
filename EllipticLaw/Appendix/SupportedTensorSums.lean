module

public import EllipticLaw.Appendix.OrthogonalDecomposition

/-! # Appendix A.3: exact orthogonality of components supported on different blocks -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype κ]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- A finite sum of tensor monomials attached to a prescribed group. -/
def supportedTensorSum (c : κ → α → ℂ) (f : κ → α → (i : ι) → E i → ℂ)
    (g : κ) (x : (i : ι) → E i) : ℂ := ∑ a, c g a * ∏ i, f g a i (x i)

omit [DecidableEq ι] [Fintype κ] in
theorem supportedTensorSum_gram_integrable (c : κ → α → ℂ)
    (f : κ → α → (i : ι) → E i → ℂ)
    (hf : ∀ g a i, MemLp (f g a i) 2 (μ i)) (g h : κ) :
    Integrable (fun x => supportedTensorSum c f g x * conj (supportedTensorSum c f h x))
      (Measure.pi μ) := by
  apply finite_bilinear_integrable
  intro a b
  apply tensor_gram_integrable
  intro i
  exact complex_gram_integrable (hf g a i) (hf h b i)

omit [Fintype κ] in
theorem supportedTensorSum_gram_zero (c : κ → α → ℂ)
    (f : κ → α → (i : ι) → E i → ℂ) (S : κ → Finset ι)
    (hf : ∀ g a i, MemLp (f g a i) 2 (μ i))
    (houtside : ∀ g a i, i ∉ S g → f g a i = 1)
    (hcenter : ∀ g a i, i ∈ S g → (∫ x, f g a i x ∂μ i) = 0)
    (g h : κ) (hne : S g ≠ S h) :
    (∫ x, supportedTensorSum c f g x * conj (supportedTensorSum c f h x) ∂Measure.pi μ) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S g ↔ i ∈ S h) := by
    by_contra h
    push Not at h
    exact hne (Finset.ext h)
  unfold supportedTensorSum
  rw [finite_bilinear_integral _ _ _ _ _ (fun a b => tensor_gram_integrable μ _ _
    (fun j => complex_gram_integrable (hf g a j) (hf h b j)))]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have hz : (∫ x, (∏ j, f g a j (x j)) * conj (∏ j, f h b j (x j)) ∂Measure.pi μ) = 0 := by
    apply tensor_gram_zero_of_factor_zero
    refine ⟨i, ?_⟩
    by_cases hg : i ∈ S g
    · have hh : i ∉ S h := by tauto
      rw [houtside h b i hh]
      simpa only [Pi.one_apply, map_one, mul_one] using hcenter g a i hg
    · have hh : i ∈ S h := by tauto
      rw [houtside g a i hg]
      simp only [Pi.one_apply, one_mul, integral_conj, hcenter h b i hh, map_zero]
  rw [hz, mul_zero]

/-- Pythagoras for support groups. The identity contains no factor depending on the number of groups. -/
theorem supportedTensorSum_second_moment (c : κ → α → ℂ)
    (f : κ → α → (i : ι) → E i → ℂ) (S : κ → Finset ι)
    (hf : ∀ g a i, MemLp (f g a i) 2 (μ i))
    (houtside : ∀ g a i, i ∉ S g → f g a i = 1)
    (hcenter : ∀ g a i, i ∈ S g → (∫ x, f g a i x ∂μ i) = 0)
    (hS : Function.Injective S) :
    (∫ x, ‖∑ g, supportedTensorSum c f g x‖ ^ 2 ∂Measure.pi μ) =
      ∑ g, ∫ x, ‖supportedTensorSum c f g x‖ ^ 2 ∂Measure.pi μ := by
  apply orthogonal_sum_second_moment
  · exact supportedTensorSum_gram_integrable μ c f hf
  · intro g h hne
    exact supportedTensorSum_gram_zero μ c f S hf houtside hcenter g h (fun he => hne (hS he))

end EllipticLaw
