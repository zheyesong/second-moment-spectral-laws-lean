module

public import EllipticLaw.Appendix.CenteredSupportFeatures

/-! # Appendix A.3: group centered features without losing second-moment constants -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {α κ Ω : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]

def groupedFeatureSum (c : α → ℂ) (t : α → Ω → ℂ) (g : α → κ) (k : κ) (x : Ω) : ℂ :=
  ∑ a, if g a = k then c a * t a x else 0

theorem sum_groupedFeatureSum (c : α → ℂ) (t : α → Ω → ℂ) (g : α → κ) (x : Ω) :
    (∑ k, groupedFeatureSum c t g k x) = ∑ a, c a * t a x := by
  unfold groupedFeatureSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype κ] in
theorem groupedFeatureSum_eq_blockProjection (c : α → ℂ)
    (f : α → (i : ι) → E i → ℂ) (g : α → κ) (S : κ → Finset ι)
    (hout : ∀ a i, i ∉ S (g a) → f a i = 1)
    (hzero : ∀ a i, i ∈ S (g a) → (∫ x, f a i x ∂μ i) = 0)
    (hS : Function.Injective S) (k : κ) (x : (i : ι) → E i) :
    groupedFeatureSum c (fun a x => ∏ i, f a i (x i)) g k x = blockProjection μ c f (S k) x := by
  classical
  rw [blockProjection_eq_centeredSupportComponent μ c f (S ∘ g) hout hzero]
  unfold centeredSupportComponent groupedFeatureSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Function.comp_apply, hS.eq_iff]

theorem groupedSupportFeatures_second_moment (c : α → ℂ)
    (f : α → (i : ι) → E i → ℂ) (g : α → κ) (S : κ → Finset ι)
    (hf : ∀ a i, MemLp (f a i) 2 (μ i))
    (hout : ∀ a i, i ∉ S (g a) → f a i = 1)
    (hzero : ∀ a i, i ∈ S (g a) → (∫ x, f a i x ∂μ i) = 0)
    (hS : Function.Injective S) :
    (∫ x, ‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2 ∂Measure.pi μ) =
      ∑ k, ∫ x, ‖groupedFeatureSum c (fun a x => ∏ i, f a i (x i)) g k x‖ ^ 2 ∂Measure.pi μ := by
  calc
    _ = ∫ x, ‖∑ k, groupedFeatureSum c (fun a x => ∏ i, f a i (x i)) g k x‖ ^ 2 ∂Measure.pi μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [sum_groupedFeatureSum c (fun a x => ∏ i, f a i (x i)) g x]
    _ = _ := by
      apply orthogonal_sum_second_moment
      · intro k l
        have heqk := funext (groupedFeatureSum_eq_blockProjection μ c f g S hout hzero hS k)
        have heql := funext (groupedFeatureSum_eq_blockProjection μ c f g S hout hzero hS l)
        rw [heqk, heql]
        exact blockProjection_gram_integrable μ c f (S k) (S l) hf
      · intro k l hne
        have heqk := funext (groupedFeatureSum_eq_blockProjection μ c f g S hout hzero hS k)
        have heql := funext (groupedFeatureSum_eq_blockProjection μ c f g S hout hzero hS l)
        rw [heqk, heql]
        exact blockProjection_gram_zero μ c f (S k) (S l) hf (fun h => hne (hS h))

end EllipticLaw
