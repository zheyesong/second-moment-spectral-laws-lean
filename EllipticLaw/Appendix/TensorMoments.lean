module

public import EllipticLaw.Basic

/-!
# Appendix A.1: finite tensor-product second moments

This file proves the Fubini and finite-Gram-matrix calculation behind the
orthogonality argument. Integrability is local to each independent block; no
fourth moment of an individual pair coordinate is assumed.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

/-- Complex squared norm expressed without the square root in the norm. -/
theorem norm_sq_as_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  simpa only [Complex.normSq_eq_norm_sq] using (Complex.mul_conj z).symm

/-- The finite Gram expansion before any product-space factorization. -/
theorem complex_finite_sum_gram {α : Type*} [Fintype α] (c t : α → ℂ) :
    ((‖∑ a, c a * t a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (c a * conj (c b)) * (t a * conj (t b)) := by
  rw [norm_sq_as_mul_conj, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul]
  ring

theorem complex_finite_bilinear {α β : Type*} [Fintype α] [Fintype β]
    (c t : α → ℂ) (d u : β → ℂ) :
    (∑ a, c a * t a) * conj (∑ b, d b * u b) =
      ∑ a, ∑ b, (c a * conj (d b)) * (t a * conj (u b)) := by
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul]
  ring

theorem finite_bilinear_integrable {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) (c : α → ℂ) (t : α → Ω → ℂ) (d : β → ℂ) (u : β → Ω → ℂ)
    (h : ∀ a b, Integrable (fun x => t a x * conj (u b x)) μ) :
    Integrable (fun x => (∑ a, c a * t a x) * conj (∑ b, d b * u b x)) μ := by
  have hi : Integrable (fun x => ∑ a, ∑ b,
      (c a * conj (d b)) * (t a x * conj (u b x))) μ := by
    apply integrable_finsetSum
    intro a _
    apply integrable_finsetSum
    intro b _
    exact (h a b).const_mul _
  apply hi.congr
  filter_upwards [] with x
  exact (complex_finite_bilinear c (fun a => t a x) d (fun b => u b x)).symm

theorem finite_bilinear_integral {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) (c : α → ℂ) (t : α → Ω → ℂ) (d : β → ℂ) (u : β → Ω → ℂ)
    (h : ∀ a b, Integrable (fun x => t a x * conj (u b x)) μ) :
    (∫ x, (∑ a, c a * t a x) * conj (∑ b, d b * u b x) ∂μ) =
      ∑ a, ∑ b, (c a * conj (d b)) * (∫ x, t a x * conj (u b x) ∂μ) := by
  simp_rw [complex_finite_bilinear]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      exact integral_const_mul _ _
    · intro b _
      exact (h a b).const_mul _
  · intro a _
    apply integrable_finsetSum
    intro b _
    exact (h a b).const_mul _

theorem finite_sum_norm_sq_integrable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (c : α → ℂ) (t : α → Ω → ℂ)
    (h : ∀ a b, Integrable (fun x => t a x * conj (t b x)) μ) :
    Integrable (fun x => ‖∑ a, c a * t a x‖ ^ 2) μ := by
  have hi : Integrable (fun x => ∑ a, ∑ b,
      (c a * conj (c b)) * (t a x * conj (t b x))) μ := by
    apply integrable_finsetSum
    intro a _
    apply integrable_finsetSum
    intro b _
    exact (h a b).const_mul _
  have heq : (fun x => ∑ a, ∑ b, (c a * conj (c b)) * (t a x * conj (t b x))) =
      fun x => ((‖∑ a, c a * t a x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    exact (complex_finite_sum_gram c (fun a => t a x)).symm
  rw [heq] at hi
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re

/-- Exact finite-sum second moment, with every integrability hypothesis exposed. -/
theorem finite_sum_second_moment {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (c : α → ℂ) (t : α → Ω → ℂ)
    (h : ∀ a b, Integrable (fun x => t a x * conj (t b x)) μ) :
    ((∫ x, ‖∑ a, c a * t a x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ a, ∑ b, (c a * conj (c b)) * (∫ x, t a x * conj (t b x) ∂μ) := by
  rw [← integral_complex_ofReal]
  simp_rw [complex_finite_sum_gram]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      exact integral_const_mul _ _
    · intro b _
      exact (h a b).const_mul _
  · intro a _
    apply integrable_finsetSum
    intro b _
    exact (h a b).const_mul _

variable {ι : Type*} [Fintype ι]
variable {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
variable (μ : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (μ i)]

/-- The Gram product of two tensor monomials factors over independent blocks. -/
theorem tensor_gram_integral (f g : (i : ι) → E i → ℂ) :
    (∫ x, (∏ i, f i (x i)) * conj (∏ i, g i (x i)) ∂Measure.pi μ) =
      ∏ i, ∫ y, f i y * conj (g i y) ∂μ i := by
  simpa only [map_prod, ← Finset.prod_mul_distrib] using
    (integral_fintype_prod_eq_prod (fun i y => f i y * conj (g i y)) (μ := μ))

theorem tensor_gram_integrable (f g : (i : ι) → E i → ℂ)
    (h : ∀ i, Integrable (fun y => f i y * conj (g i y)) (μ i)) :
    Integrable (fun x => (∏ i, f i (x i)) * conj (∏ i, g i (x i))) (Measure.pi μ) := by
  simpa only [map_prod, ← Finset.prod_mul_distrib] using
    Integrable.fintype_prod_dep h

/-- A single centered factor is sufficient for orthogonality of distinct
unordered supports in the cycle expansion. -/
theorem tensor_gram_zero_of_factor_zero (f g : (i : ι) → E i → ℂ)
    (h : ∃ i, (∫ y, f i y * conj (g i y) ∂μ i) = 0) :
    (∫ x, (∏ i, f i (x i)) * conj (∏ i, g i (x i)) ∂Measure.pi μ) = 0 := by
  rw [tensor_gram_integral]
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

variable {α : Type*} [Fintype α]

omit [∀ i, MeasurableSpace (E i)] in
/-- Pointwise finite Gram expansion. This algebraic identity is independent of
the probability measures. -/
theorem tensor_sum_norm_sq_expand (c : α → ℂ) (f : (a : α) → (i : ι) → E i → ℂ)
    (x : (i : ι) → E i) :
    ((‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (c a * conj (c b)) * ∏ i, f a i (x i) * conj (f b i (x i)) := by
  rw [norm_sq_as_mul_conj, map_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

/-- All finite tensor combinations have integrable squared modulus when their
local Gram entries are integrable. -/
theorem tensor_sum_norm_sq_integrable (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ)
    (h : ∀ a b i, Integrable (fun y => f a i y * conj (f b i y)) (μ i)) :
    Integrable (fun x => ‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2) (Measure.pi μ) := by
  have hi : Integrable
      (fun x => ∑ a, ∑ b, (c a * conj (c b)) *
        ∏ i, f a i (x i) * conj (f b i (x i))) (Measure.pi μ) := by
    apply integrable_finsetSum
    intro a _
    apply integrable_finsetSum
    intro b _
    exact (Integrable.fintype_prod_dep (h a b)).const_mul _
  have heq : (fun x : (i : ι) → E i => ∑ a, ∑ b, (c a * conj (c b)) *
      ∏ i, f a i (x i) * conj (f b i (x i))) =
      fun x => ((‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    exact (tensor_sum_norm_sq_expand c f x).symm
  rw [heq] at hi
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re

/-- The exact second moment of a finite tensor combination is its finite Gram
sum. This is the probability-theoretic part of the cycle expansion in A.1. -/
theorem tensor_sum_second_moment (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ)
    (h : ∀ a b i, Integrable (fun y => f a i y * conj (f b i y)) (μ i)) :
    ((∫ x, ‖∑ a, c a * ∏ i, f a i (x i)‖ ^ 2 ∂Measure.pi μ : ℝ) : ℂ) =
      ∑ a, ∑ b, (c a * conj (c b)) *
        ∏ i, ∫ y, f a i y * conj (f b i y) ∂μ i := by
  rw [← integral_complex_ofReal]
  simp_rw [tensor_sum_norm_sq_expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_const_mul]
      congr 1
      exact integral_fintype_prod_eq_prod (fun i y => f a i y * conj (f b i y))
    · intro b _
      exact (Integrable.fintype_prod_dep (h a b)).const_mul _
  · intro a _
    apply integrable_finsetSum
    intro b _
    exact (Integrable.fintype_prod_dep (h a b)).const_mul _

variable {κ : Type*} [Fintype κ]
variable {F : κ → Type*} [∀ j, MeasurableSpace (F j)]
variable (ν : (j : κ) → Measure (F j)) [∀ j, SigmaFinite (ν j)]

/-- The concrete matrix sample space is a product of two finite product spaces:
one for diagonal labels and one for unordered pairs. -/
theorem tensor_product_gram_integrable
    (f f' : (i : ι) → E i → ℂ) (g g' : (j : κ) → F j → ℂ)
    (hf : ∀ i, Integrable (fun x => f i x * conj (f' i x)) (μ i))
    (hg : ∀ j, Integrable (fun x => g j x * conj (g' j x)) (ν j)) :
    Integrable (fun ω : ((i : ι) → E i) × ((j : κ) → F j) =>
      ((∏ i, f i (ω.1 i)) * ∏ j, g j (ω.2 j)) *
        conj ((∏ i, f' i (ω.1 i)) * ∏ j, g' j (ω.2 j)))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  have h := (tensor_gram_integrable μ f f' hf).mul_prod
    (tensor_gram_integrable ν g g' hg)
  convert h using 1
  funext ω
  rw [map_mul]
  ring

theorem tensor_product_gram_integral
    (f f' : (i : ι) → E i → ℂ) (g g' : (j : κ) → F j → ℂ) :
    (∫ ω : ((i : ι) → E i) × ((j : κ) → F j),
      ((∏ i, f i (ω.1 i)) * ∏ j, g j (ω.2 j)) *
        conj ((∏ i, f' i (ω.1 i)) * ∏ j, g' j (ω.2 j))
      ∂(Measure.pi μ).prod (Measure.pi ν)) =
      (∏ i, ∫ x, f i x * conj (f' i x) ∂μ i) *
        ∏ j, ∫ x, g j x * conj (g' j x) ∂ν j := by
  have heq : (fun ω : ((i : ι) → E i) × ((j : κ) → F j) =>
      ((∏ i, f i (ω.1 i)) * ∏ j, g j (ω.2 j)) *
        conj ((∏ i, f' i (ω.1 i)) * ∏ j, g' j (ω.2 j))) =
      fun ω => ((∏ i, f i (ω.1 i)) * conj (∏ i, f' i (ω.1 i))) *
        ((∏ j, g j (ω.2 j)) * conj (∏ j, g' j (ω.2 j))) := by
    funext ω
    rw [map_mul]
    ring
  rw [heq]
  calc
    _ = (∫ x, (∏ i, f i (x i)) * conj (∏ i, f' i (x i)) ∂Measure.pi μ) *
        (∫ x, (∏ j, g j (x j)) * conj (∏ j, g' j (x j)) ∂Measure.pi ν) :=
      integral_prod_mul
        (fun x : (i : ι) → E i => (∏ i, f i (x i)) * conj (∏ i, f' i (x i)))
        (fun x : (j : κ) → F j => (∏ j, g j (x j)) * conj (∏ j, g' j (x j)))
    _ = _ := by rw [tensor_gram_integral, tensor_gram_integral]

/-- A second moment for a sum of products on the two independent block families. -/
theorem tensor_product_sum_second_moment (c : α → ℂ)
    (f : (a : α) → (i : ι) → E i → ℂ) (g : (a : α) → (j : κ) → F j → ℂ)
    (hf : ∀ a b i, Integrable (fun x => f a i x * conj (f b i x)) (μ i))
    (hg : ∀ a b j, Integrable (fun x => g a j x * conj (g b j x)) (ν j)) :
    ((∫ ω : ((i : ι) → E i) × ((j : κ) → F j),
      ‖∑ a, c a * ((∏ i, f a i (ω.1 i)) * ∏ j, g a j (ω.2 j))‖ ^ 2
      ∂(Measure.pi μ).prod (Measure.pi ν) : ℝ) : ℂ) =
      ∑ a, ∑ b, (c a * conj (c b)) *
        ((∏ i, ∫ x, f a i x * conj (f b i x) ∂μ i) *
          ∏ j, ∫ x, g a j x * conj (g b j x) ∂ν j) := by
  rw [finite_sum_second_moment _ c _ (fun a b =>
    tensor_product_gram_integrable μ ν (f a) (f b) (g a) (g b) (hf a b) (hg a b))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [tensor_product_gram_integral]

end EllipticLaw
