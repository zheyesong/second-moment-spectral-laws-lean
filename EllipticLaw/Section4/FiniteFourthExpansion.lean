module

public import EllipticLaw.Appendix.TensorMoments

/-! # A finite fourth-moment expansion with arbitrary unit phases -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def quadrupleOfPairs {α : Type*} (p : (α × α) × (α × α)) : Fin 4 → α :=
  Fin.cases p.1.1 (Fin.cases p.1.2 (Fin.cases p.2.1 (fun _ => p.2.2)))

@[simp] theorem quadrupleOfPairs_zero {α : Type*} (p : (α × α) × (α × α)) : quadrupleOfPairs p 0 = p.1.1 := rfl
@[simp] theorem quadrupleOfPairs_one {α : Type*} (p : (α × α) × (α × α)) : quadrupleOfPairs p 1 = p.1.2 := rfl
@[simp] theorem quadrupleOfPairs_two {α : Type*} (p : (α × α) × (α × α)) : quadrupleOfPairs p 2 = p.2.1 := rfl
@[simp] theorem quadrupleOfPairs_three {α : Type*} (p : (α × α) × (α × α)) : quadrupleOfPairs p 3 = p.2.2 := rfl

def finFourPairsEquiv (α : Type*) : (Fin 4 → α) ≃ ((α × α) × (α × α)) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun := quadrupleOfPairs
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

@[simp] theorem finFourPairsEquiv_symm_apply {α : Type*} (p : (α × α) × (α × α)) :
    (finFourPairsEquiv α).symm p = quadrupleOfPairs p := rfl

theorem finite_sum_square_eq_pair_sum {α : Type*} [Fintype α] (c t : α → ℂ) :
    (∑ a, c a * t a) ^ 2 = ∑ p : α × α, (c p.1 * c p.2) * (t p.1 * t p.2) := by
  rw [pow_two, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem finite_sum_fourth_integrable_bound {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) (c : α → ℂ) (t : α → Ω → ℂ) (hc : ∀ a, ‖c a‖ = 1)
    (hi : ∀ p : Fin 4 → α, Integrable (fun x => t (p 0) x * t (p 1) x *
      conj (t (p 2) x) * conj (t (p 3) x)) μ) :
    Integrable (fun x => ‖∑ a, c a * t a x‖ ^ 4) μ ∧
      (∫ x, ‖∑ a, c a * t a x‖ ^ 4 ∂μ) ≤ ∑ p : Fin 4 → α,
        ‖∫ x, t (p 0) x * t (p 1) x * conj (t (p 2) x) * conj (t (p 3) x) ∂μ‖ := by
  let C : α × α → ℂ := fun p => c p.1 * c p.2
  let T : (α × α) → Ω → ℂ := fun p x => t p.1 x * t p.2 x
  have hGram (a b : α × α) : Integrable (fun x => T a x * conj (T b x)) μ := by
    apply (hi (quadrupleOfPairs (a, b))).congr
    filter_upwards [] with x
    simp only [quadrupleOfPairs_zero, quadrupleOfPairs_one, quadrupleOfPairs_two, quadrupleOfPairs_three,
      T, map_mul]
    ring
  have heFun : (fun x => ‖∑ p, C p * T p x‖ ^ 2) = (fun x => ‖∑ a, c a * t a x‖ ^ 4) := by
    funext x
    have he := finite_sum_square_eq_pair_sum c (fun a => t a x)
    change ‖∑ p : α × α, (c p.1 * c p.2) * (t p.1 x * t p.2 x)‖ ^ 2 = _
    rw [← he, norm_pow]
    ring
  have hiF := finite_sum_norm_sq_integrable μ C T hGram
  rw [heFun] at hiF
  refine ⟨hiF, ?_⟩
  have hExpand := finite_sum_second_moment μ C T hGram
  rw [heFun] at hExpand
  have hNorm : (∫ x, ‖∑ a, c a * t a x‖ ^ 4 ∂μ) =
      ‖∑ a, ∑ b, (C a * conj (C b)) * (∫ x, T a x * conj (T b x) ∂μ)‖ := by
    have hh := congrArg norm hExpand
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun x => pow_nonneg (norm_nonneg _) 4))] using! hh
  rw [hNorm]
  calc
    _ ≤ ∑ a, ‖∑ b, (C a * conj (C b)) * (∫ x, T a x * conj (T b x) ∂μ)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ∑ b, ‖(C a * conj (C b)) * (∫ x, T a x * conj (T b x) ∂μ)‖ :=
      Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
    _ = ∑ a : α × α, ∑ b : α × α, ‖∫ x, T a x * conj (T b x) ∂μ‖ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [norm_mul, Complex.norm_conj, C, hc, one_mul]
    _ = _ := by
      have he := (finFourPairsEquiv α).symm.sum_comp (fun p : Fin 4 → α =>
        ‖∫ x, t (p 0) x * t (p 1) x * conj (t (p 2) x) * conj (t (p 3) x) ∂μ‖)
      rw [Fintype.sum_prod_type] at he
      convert he using 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [finFourPairsEquiv_symm_apply, quadrupleOfPairs_zero, quadrupleOfPairs_one, quadrupleOfPairs_two,
        quadrupleOfPairs_three, T, map_mul]
      ring

end EllipticLaw.Section4
