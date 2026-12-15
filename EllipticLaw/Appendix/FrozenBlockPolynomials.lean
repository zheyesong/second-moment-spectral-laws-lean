module

public import EllipticLaw.Appendix.FiniteBlockPolynomial

/-! # Logarithmic integrability after fixing any subset of the independent blocks -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {κ : ι → Type*} [∀ i, Fintype (κ i)]

def freezeCoordinates (T : Finset ι) (x y : (i : ι) → E i) : (i : ι) → E i :=
  fun i => if i ∈ T then x i else y i

omit [Fintype ι] [∀ i, MeasurableSpace (E i)] in
theorem finiteBlockPolynomial_freeze (φ : (i : ι) → κ i → E i → ℂ)
    (S T : Finset ι) (c : α → ℂ) (a : α → (i : ι) → κ i → ℂ)
    (x y : (i : ι) → E i) :
    finiteBlockPolynomial φ S c a (freezeCoordinates T x y) =
      finiteBlockPolynomial φ (S.filter (fun i => i ∉ T))
        (fun r => c r * ∏ i ∈ S.filter (fun i => i ∈ T), blockLinearCombination φ (a r) i (x i)) a y := by
  unfold finiteBlockPolynomial
  apply Finset.sum_congr rfl
  intro r _
  dsimp only
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ T)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    simp [freezeCoordinates, hi.2]
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    simp [freezeCoordinates, hi.2]

theorem finiteBlockPolynomial_log_integrable_total
    (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (φ : (i : ι) → κ i → E i → ℂ) (sys : ∀ i, PolynomialBlockSystem (μ i) (φ i))
    (S : Finset ι) (c : α → ℂ) (a : α → (i : ι) → κ i → ℂ) :
    Integrable (fun x => Real.log ‖finiteBlockPolynomial φ S c a x‖) (Measure.pi μ) := by
  by_cases h : ∃ x, finiteBlockPolynomial φ S c a x ≠ 0
  · obtain ⟨x, hx⟩ := h
    exact (finiteBlockPolynomial_log_integrable μ φ sys S c a x hx).2
  · push Not at h
    simp_rw [h, norm_zero, Real.log_zero]
    exact integrable_const (0 : ℝ)

theorem finiteBlockPolynomial_frozen_log_integrable
    (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (φ : (i : ι) → κ i → E i → ℂ) (sys : ∀ i, PolynomialBlockSystem (μ i) (φ i))
    (S T : Finset ι) (c : α → ℂ) (a : α → (i : ι) → κ i → ℂ) (x : (i : ι) → E i) :
    Integrable (fun y => Real.log ‖finiteBlockPolynomial φ S c a (freezeCoordinates T x y)‖)
      (Measure.pi μ) := by
  simp_rw [finiteBlockPolynomial_freeze]
  exact finiteBlockPolynomial_log_integrable_total μ φ sys _ _ a

end EllipticLaw
