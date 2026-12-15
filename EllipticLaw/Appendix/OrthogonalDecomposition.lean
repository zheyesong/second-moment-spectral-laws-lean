module

public import EllipticLaw.Appendix.PairMoments

/-!
# Appendix A.1: decomposition by active independent blocks

Center each block factor and expand the product over the active block set.
Distinct active sets are orthogonal because one block is centered on exactly
one side of their Gram product. This is the support-orthogonality mechanism of
the cycle expansion.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

/-- Finite Pythagoras for square-integrable complex random variables. -/
theorem orthogonal_sum_second_moment {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (t : α → Ω → ℂ)
    (h : ∀ a b, Integrable (fun x => t a x * conj (t b x)) μ)
    (hortho : ∀ a b, a ≠ b → (∫ x, t a x * conj (t b x) ∂μ) = 0) :
    (∫ x, ‖∑ a, t a x‖ ^ 2 ∂μ) = ∑ a, ∫ x, ‖t a x‖ ^ 2 ∂μ := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ a, ∑ b, ∫ x, t a x * conj (t b x) ∂μ := by
      simpa only [one_mul, map_one, mul_one] using
        finite_sum_second_moment μ (fun _ => (1 : ℂ)) t h
    _ = ∑ a, ∫ x, t a x * conj (t a x) ∂μ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_eq_single a
      · intro b _ hba
        exact hortho a b (Ne.symm hba)
      · simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [] with x
      exact (norm_sq_as_mul_conj (t a x)).symm

variable {ι : Type*} [DecidableEq ι]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- A factor is centered precisely when its block is active. -/
def centeredBlockFactor (f : (i : ι) → E i → ℂ) (B : Finset ι) (i : ι) (x : E i) : ℂ :=
  if i ∈ B then f i x - ∫ y, f i y ∂μ i else ∫ y, f i y ∂μ i

theorem centeredBlockFactor_memLp (f : (i : ι) → E i → ℂ) (B : Finset ι) (i : ι)
    (hf : MemLp (f i) 2 (μ i)) : MemLp (centeredBlockFactor μ f B i) 2 (μ i) := by
  unfold centeredBlockFactor
  split_ifs
  · convert hf.sub (memLp_const (∫ y, f i y ∂μ i)) using 1
  · exact memLp_const _

theorem centeredBlockFactor_integral (f : (i : ι) → E i → ℂ) (B : Finset ι) (i : ι)
    (hf : Integrable (f i) (μ i)) :
    (∫ x, centeredBlockFactor μ f B i x ∂μ i) = if i ∈ B then 0 else ∫ y, f i y ∂μ i := by
  by_cases hi : i ∈ B
  · simp only [centeredBlockFactor, hi, ite_true]
    rw [integral_sub hf (integrable_const _)]
    simp
  · simp [centeredBlockFactor, hi]

/-- If a block is active on one side only, its local Gram factor vanishes. -/
theorem centeredBlockFactor_gram_zero (f g : (i : ι) → E i → ℂ)
    (B C : Finset ι) (i : ι) (hf : Integrable (f i) (μ i))
    (hiB : i ∈ B) (hiC : i ∉ C) :
    (∫ x, centeredBlockFactor μ f B i x *
      conj (centeredBlockFactor μ g C i x) ∂μ i) = 0 := by
  simp only [centeredBlockFactor, hiB, hiC, ite_true, ite_false]
  rw [integral_mul_const, integral_sub hf (integrable_const _)]
  simp

variable [Fintype ι]
variable {α : Type*} [Fintype α]

def blockProjection (c : α → ℂ) (f : (a : α) → (i : ι) → E i → ℂ)
    (B : Finset ι) (x : (i : ι) → E i) : ℂ :=
  ∑ a, c a * ∏ i, centeredBlockFactor μ (f a) B i (x i)

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Algebraic expansion into active block sets. No integrability is needed for
the identity itself. -/
theorem tensor_sum_eq_blockProjections (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ) (x : (i : ι) → E i) :
    (∑ a, c a * ∏ i, f a i (x i)) = ∑ B : Finset ι, blockProjection μ c f B x := by
  classical
  have hprod (a : α) : (∏ i, f a i (x i)) =
      ∑ B : Finset ι, ∏ i, centeredBlockFactor μ (f a) B i (x i) := by
    calc
      _ = ∏ i, ((f a i (x i) - ∫ y, f a i y ∂μ i) + ∫ y, f a i y ∂μ i) := by
        apply Finset.prod_congr rfl
        intro i _
        ring
      _ = ∑ B : Finset ι,
          (∏ i ∈ B, (f a i (x i) - ∫ y, f a i y ∂μ i)) *
            ∏ i ∈ Bᶜ, ∫ y, f a i y ∂μ i := Fintype.prod_add _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro B _
        have hB : Finset.univ.filter (fun i => i ∈ B) = B := by ext i; simp
        have hBc : Finset.univ.filter (fun i => i ∉ B) = Bᶜ := by ext i; simp
        simp only [centeredBlockFactor, Finset.prod_ite, hB, hBc]
  calc
    _ = ∑ a, c a * ∑ B : Finset ι, ∏ i, centeredBlockFactor μ (f a) B i (x i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hprod a]
    _ = ∑ a, ∑ B : Finset ι, c a * ∏ i, centeredBlockFactor μ (f a) B i (x i) := by
      simp_rw [Finset.mul_sum]
    _ = _ := Finset.sum_comm

theorem blockTensor_gram_integrable
    (f g : (i : ι) → E i → ℂ) (B C : Finset ι)
    (hf : ∀ i, MemLp (f i) 2 (μ i)) (hg : ∀ i, MemLp (g i) 2 (μ i)) :
    Integrable (fun x => (∏ i, centeredBlockFactor μ f B i (x i)) *
      conj (∏ i, centeredBlockFactor μ g C i (x i))) (Measure.pi μ) := by
  apply tensor_gram_integrable
  intro i
  exact complex_gram_integrable (centeredBlockFactor_memLp μ f B i (hf i))
    (centeredBlockFactor_memLp μ g C i (hg i))

theorem blockProjection_gram_integrable (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ) (B C : Finset ι)
    (hf : ∀ a i, MemLp (f a i) 2 (μ i)) :
    Integrable (fun x => blockProjection μ c f B x * conj (blockProjection μ c f C x))
      (Measure.pi μ) := by
  unfold blockProjection
  apply finite_bilinear_integrable
  intro a b
  exact blockTensor_gram_integrable μ (f a) (f b) B C (hf a) (hf b)

theorem blockProjection_gram_zero (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ) (B C : Finset ι)
    (hf : ∀ a i, MemLp (f a i) 2 (μ i)) (hne : B ≠ C) :
    (∫ x, blockProjection μ c f B x * conj (blockProjection μ c f C x) ∂Measure.pi μ) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ B ↔ i ∈ C) := by
    by_contra h
    push Not at h
    exact hne (Finset.ext h)
  unfold blockProjection
  rw [finite_bilinear_integral _ _ _ _ _
    (fun a b => blockTensor_gram_integrable μ (f a) (f b) B C (hf a) (hf b))]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have hlocal : (∫ x, centeredBlockFactor μ (f a) B i x *
      conj (centeredBlockFactor μ (f b) C i x) ∂μ i) = 0 := by
    by_cases hiB : i ∈ B
    · have hiC : i ∉ C := by tauto
      exact centeredBlockFactor_gram_zero μ (f a) (f b) B C i
        ((hf a i).integrable (by norm_num)) hiB hiC
    · have hiC : i ∈ C := by tauto
      simp only [centeredBlockFactor, hiB, hiC, ite_false, ite_true]
      rw [integral_const_mul, integral_conj,
        integral_sub ((hf b i).integrable (by norm_num)) (integrable_const _)]
      simp
  rw [tensor_gram_integral]
  have hp : (∏ j, ∫ x, centeredBlockFactor μ (f a) B j x *
      conj (centeredBlockFactor μ (f b) C j x) ∂μ j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hlocal
  rw [hp, mul_zero]

/-- The full orthogonal active-support decomposition of a finite tensor sum.
For the determinant, the remaining cycle calculation identifies which active
supports survive and evaluates the norm of each surviving component. -/
theorem tensor_sum_second_moment_by_active_blocks (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ)
    (hf : ∀ a i, MemLp (f a i) 2 (μ i)) :
    (∫ x, ‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2 ∂Measure.pi μ) =
      ∑ B : Finset ι, ∫ x, ‖blockProjection μ c f B x‖ ^ 2 ∂Measure.pi μ := by
  simp_rw [tensor_sum_eq_blockProjections μ c f]
  apply orthogonal_sum_second_moment
  · intro B C
    exact blockProjection_gram_integrable μ c f B C hf
  · intro B C hne
    exact blockProjection_gram_zero μ c f B C hf hne

end EllipticLaw
