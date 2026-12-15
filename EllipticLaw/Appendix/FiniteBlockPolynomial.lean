module

public import EllipticLaw.Appendix.PolynomialBlockSystem
public import EllipticLaw.Appendix.CoordinateResampling

/-! # Finite sums of independent polynomial blocks -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
  {κ : ι → Type*} [∀ i, Fintype (κ i)]

def blockLinearCombination (φ : (i : ι) → κ i → E i → ℂ)
    (a : (i : ι) → κ i → ℂ) (i : ι) (x : E i) : ℂ := ∑ k, a i k * φ i k x

def finiteBlockPolynomial (φ : (i : ι) → κ i → E i → ℂ)
    (S : Finset ι) (c : α → ℂ) (a : α → (i : ι) → κ i → ℂ) (x : (i : ι) → E i) : ℂ :=
  ∑ r, c r * ∏ i ∈ S, blockLinearCombination φ (a r) i (x i)

omit [Fintype ι] [DecidableEq ι] in
theorem finiteBlockPolynomial_measurable (φ : (i : ι) → κ i → E i → ℂ)
    (hm : ∀ i k, Measurable (φ i k)) (S : Finset ι) (c : α → ℂ)
    (a : α → (i : ι) → κ i → ℂ) : Measurable (finiteBlockPolynomial φ S c a) := by
  unfold finiteBlockPolynomial blockLinearCombination
  fun_prop

theorem finiteBlockPolynomial_memLp (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (φ : (i : ι) → κ i → E i → ℂ) (hL : ∀ i k, MemLp (φ i k) 2 (μ i))
    (S : Finset ι) (c : α → ℂ) (a : α → (i : ι) → κ i → ℂ) :
    MemLp (finiteBlockPolynomial φ S c a) 2 (Measure.pi μ) := by
  unfold finiteBlockPolynomial
  apply memLp_finsetSum
  intro r _
  apply MemLp.const_mul
  have hlocal (i : ι) : MemLp (blockLinearCombination φ (a r) i) 2 (μ i) := by
    apply memLp_finsetSum
    intro k _
    exact (hL i k).const_mul _
  let f : (i : ι) → E i → ℂ := fun i => if i ∈ S then blockLinearCombination φ (a r) i else fun _ => 1
  have hf : ∀ i, MemLp (f i) 2 (μ i) := by
    intro i
    dsimp only [f]
    split_ifs
    · exact hlocal i
    · exact memLp_const _
  have hh := tensor_memLp_two μ f hf
  have hprod (x : (i : ι) → E i) : (∏ i, f i (x i)) = ∏ i ∈ S, blockLinearCombination φ (a r) i (x i) := by
    dsimp only [f]
    simp only [ite_apply]
    simp
  simpa only [hprod] using! hh

omit [Fintype ι] [∀ i, MeasurableSpace (E i)] in
theorem finiteBlockPolynomial_resample (φ : (i : ι) → κ i → E i → ℂ)
    (S : Finset ι) (i : ι) (hi : i ∉ S) (c : α → ℂ)
    (a : α → (j : ι) → κ j → ℂ) (x : (j : ι) → E j) (y : E i) :
    finiteBlockPolynomial φ (insert i S) c a (Function.update x i y) =
      ∑ k, finiteBlockPolynomial φ S (fun r => c r * a r i k) a x * φ i k y := by
  have hprod (r : α) :
      (∏ j ∈ S, blockLinearCombination φ (a r) j (Function.update x i y j)) =
        ∏ j ∈ S, blockLinearCombination φ (a r) j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  unfold finiteBlockPolynomial
  simp only [Finset.prod_insert hi, Function.update_self]
  simp_rw [hprod]
  simp only [blockLinearCombination]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem finiteBlockPolynomial_log_integrable
    (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (φ : (i : ι) → κ i → E i → ℂ) (sys : ∀ i, PolynomialBlockSystem (μ i) (φ i))
    (S : Finset ι) (c : α → ℂ) (a : α → (i : ι) → κ i → ℂ)
    (x₀ : (i : ι) → E i) (hne : finiteBlockPolynomial φ S c a x₀ ≠ 0) :
    (∀ᵐ x ∂Measure.pi μ, finiteBlockPolynomial φ S c a x ≠ 0) ∧
      Integrable (fun x => Real.log ‖finiteBlockPolynomial φ S c a x‖) (Measure.pi μ) := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have heval (x : (i : ι) → E i) : finiteBlockPolynomial φ ∅ c a x = ∑ r, c r := by
      simp [finiteBlockPolynomial]
    rw [heval] at hne
    simp_rw [heval]
    exact ⟨ae_of_all _ (fun _ => hne), integrable_const _⟩
  | @insert i S hi ih =>
    let g : κ i → ((j : ι) → E j) → ℂ := fun k => finiteBlockPolynomial φ S (fun r => c r * a r i k) a
    have hfun (x : (j : ι) → E j) (y : E i) :
        finiteBlockPolynomial φ (insert i S) c a (Function.update x i y) = ∑ k, g k x * φ i k y :=
      finiteBlockPolynomial_resample φ S i hi c a x y
    obtain ⟨k, hk⟩ : ∃ k : κ i, g k x₀ ≠ 0 := by
      by_contra! hh
      apply hne
      have he := hfun x₀ (x₀ i)
      rw [Function.update_eq_self] at he
      rw [he]
      simp [hh]
    have hki := ih (fun r => c r * a r i k) hk
    have hgm : ∀ j, Measurable (g j) := fun j =>
      finiteBlockPolynomial_measurable φ (fun i k => (sys i).measurable k) S _ a
    have hgL : ∀ j, MemLp (g j) 2 (Measure.pi μ) := fun j =>
      finiteBlockPolynomial_memLp μ φ (fun i k => (sys i).memLp k) S _ a
    have hsep := separable_sum_log_integrable_of_coefficient (Measure.pi μ) (μ i)
      g (φ i) (sys i).weight (sys i).weight_pos hgm (sys i).measurable hgL (sys i).memLp
      k hki.1 hki.2 (sys i).constant_pos.le (sys i).exponent_pos (sys i).smallBall
    have hMP := coordinateResampling_measurePreserving μ i
    have hm := finiteBlockPolynomial_measurable φ (fun i k => (sys i).measurable k) (insert i S) c a
    constructor
    · have hset : MeasurableSet {x | finiteBlockPolynomial φ (insert i S) c a x ≠ 0} :=
        (measurableSet_eq_fun hm measurable_const).compl
      rw [← hMP.map_eq, ae_map_iff hMP.measurable.aemeasurable hset]
      simpa only [hfun] using! hsep.1
    · apply (hMP.integrable_comp hm.norm.log.aestronglyMeasurable).mp
      simpa only [Function.comp_def, hfun] using! hsep.2

end EllipticLaw
