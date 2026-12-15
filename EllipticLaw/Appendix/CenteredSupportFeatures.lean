module

public import EllipticLaw.Appendix.SupportedTensorSums

/-! # Appendix A.3: identify active-block projections of centered support features -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] [Fintype α] in
theorem supportedFactor_centeredBlockFactor (f : (i : ι) → E i → ℂ) (S : Finset ι)
    (hout : ∀ i, i ∉ S → f i = 1)
    (hzero : ∀ i, i ∈ S → (∫ x, f i x ∂μ i) = 0) (i : ι) :
    centeredBlockFactor μ f S i = f i := by
  funext x
  by_cases hi : i ∈ S
  · simp [centeredBlockFactor, hi, hzero i hi]
  · simp [centeredBlockFactor, hi, hout i hi]

omit [Fintype α] in
theorem supportedFactor_centeredTensor (f : (i : ι) → E i → ℂ) (S B : Finset ι)
    (hout : ∀ i, i ∉ S → f i = 1)
    (hzero : ∀ i, i ∈ S → (∫ x, f i x ∂μ i) = 0) (x : (i : ι) → E i) :
    (∏ i, centeredBlockFactor μ f B i (x i)) = if B = S then ∏ i, f i (x i) else 0 := by
  classical
  by_cases hB : B = S
  · subst B
    simp only [ite_true, supportedFactor_centeredBlockFactor μ f S hout hzero]
  · simp only [hB, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ B ↔ i ∈ S) := by
      by_contra h
      push Not at h
      exact hB (Finset.ext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hiB : i ∈ B
    · have hiS : i ∉ S := by tauto
      simp [centeredBlockFactor, hiB, hout i hiS]
    · have hiS : i ∈ S := by tauto
      simp [centeredBlockFactor, hiB, hzero i hiS]

def centeredSupportComponent (c : α → ℂ) (f : α → (i : ι) → E i → ℂ)
    (S : α → Finset ι) (B : Finset ι) (x : (i : ι) → E i) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a => S a = B), c a * ∏ i, f a i (x i)

theorem blockProjection_eq_centeredSupportComponent (c : α → ℂ)
    (f : α → (i : ι) → E i → ℂ) (S : α → Finset ι)
    (hout : ∀ a i, i ∉ S a → f a i = 1)
    (hzero : ∀ a i, i ∈ S a → (∫ x, f a i x ∂μ i) = 0)
    (B : Finset ι) (x : (i : ι) → E i) :
    blockProjection μ c f B x = centeredSupportComponent c f S B x := by
  classical
  unfold blockProjection centeredSupportComponent
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [supportedFactor_centeredTensor μ (f a) (S a) B (hout a) (hzero a)]
  by_cases h : S a = B
  · simp [h]
  · simp [h, Ne.symm h]

/-- Exact second-moment decomposition by the supports of centered features. -/
theorem centeredSupportFeatures_second_moment (c : α → ℂ)
    (f : α → (i : ι) → E i → ℂ) (S : α → Finset ι)
    (hf : ∀ a i, MemLp (f a i) 2 (μ i))
    (hout : ∀ a i, i ∉ S a → f a i = 1)
    (hzero : ∀ a i, i ∈ S a → (∫ x, f a i x ∂μ i) = 0) :
    (∫ x, ‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2 ∂Measure.pi μ) =
      ∑ B : Finset ι, ∫ x, ‖centeredSupportComponent c f S B x‖ ^ 2 ∂Measure.pi μ := by
  rw [tensor_sum_second_moment_by_active_blocks μ c f hf]
  apply Finset.sum_congr rfl
  intro B _
  congr 1
  funext x
  rw [blockProjection_eq_centeredSupportComponent μ c f S hout hzero]

end EllipticLaw
