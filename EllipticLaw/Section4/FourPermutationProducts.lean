module

public import EllipticLaw.Section4.RowFourthControls
public import EllipticLaw.Section4.QuadrupleCountingBound

/-! # Direct four-permutation products under independent entry sampling -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def entryPermutationProduct (e : ι → ι → ℂ → ℂ) (σ : Equiv.Perm ι) (x : SampleSpace ι) : ℂ :=
  ∏ i, e i (σ i) (x i (σ i))

def fourPermutationValue (e : ι → ι → ℂ → ℂ) (p : Fin 4 → Equiv.Perm ι) (x : SampleSpace ι) : ℂ :=
  entryPermutationProduct e (p 0) x * entryPermutationProduct e (p 1) x *
    conj (entryPermutationProduct e (p 2) x) * conj (entryPermutationProduct e (p 3) x)

theorem fourPermutationValue_eq_row_product (e : ι → ι → ℂ → ℂ)
    (p : Fin 4 → Equiv.Perm ι) (x : SampleSpace ι) :
    fourPermutationValue e p x = ∏ i, rowFourValue (e i) (fun r => p r i) (x i) := by
  simp only [fourPermutationValue, entryPermutationProduct, map_prod,
    rowFourValue, Finset.prod_mul_distrib]

theorem fourPermutationValue_integral (μ : ι → ι → Measure ℂ) [∀ i j, IsProbabilityMeasure (μ i j)]
    (e : ι → ι → ℂ → ℂ) (p : Fin 4 → Equiv.Perm ι) :
    (∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))) =
      ∏ i, ∫ x, rowFourValue (e i) (fun r => p r i) x ∂Measure.pi (μ i) := by
  simp_rw [fourPermutationValue_eq_row_product]
  exact integral_fintype_prod_eq_prod _

theorem fourPermutationValue_integrable
    {μ : ι → ι → Measure ℂ} [∀ i j, IsProbabilityMeasure (μ i j)]
    {e : ι → ι → ℂ → ℂ} {V k : Profile ι}
    (H : ∀ i, RowFourthControls (μ i) (e i) i (V i) (k i)) (p : Fin 4 → Equiv.Perm ι) :
    Integrable (fourPermutationValue e p) (Measure.pi (fun i => Measure.pi (μ i))) := by
  have hh := Integrable.fintype_prod_dep (fun i => (H i).rowFourValue_integrable (fun r => p r i))
  apply hh.congr
  filter_upwards [] with x
  exact (fourPermutationValue_eq_row_product e p x).symm

theorem non_even_fourPermutationValue_integral_zero
    {μ : ι → ι → Measure ℂ} [∀ i j, IsProbabilityMeasure (μ i j)]
    {e : ι → ι → ℂ → ℂ} {V k : Profile ι}
    (H : ∀ i, RowFourthControls (μ i) (e i) i (V i) (k i))
    (p : Fin 4 → Equiv.Perm ι) (hp : ¬ EvenPermutationQuadruple p) :
    (∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))) = 0 := by
  rw [fourPermutationValue_integral]
  have he : ∃ i, ¬ EvenQuadrupleRow (fun r => p r i) := by
    by_contra hn
    push Not at hn
    exact hp hn
  obtain ⟨i, hi⟩ := he
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((H i).non_even_row_integral_zero _ hi)

theorem even_fourPermutationValue_integral_bound
    {μ : ι → ι → Measure ℂ} [∀ i j, IsProbabilityMeasure (μ i j)]
    {e : ι → ι → ℂ → ℂ} {V k : Profile ι}
    (H : ∀ i, RowFourthControls (μ i) (e i) i (V i) (k i)) (p : EvenPermutationQuadruples ι) :
    ‖∫ x, fourPermutationValue e p.1 x ∂Measure.pi (fun i => Measure.pi (μ i))‖ ≤
      pairFourthWeight V k (quadruplePair p) := by
  rw [fourPermutationValue_integral, norm_prod, pairFourthWeight_row_formula]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  exact (H i).even_row_integral_bound (fun r => p.1 r i) (p.2 i)

theorem sum_fourPermutationValue_integral_norm_bound
    {μ : ι → ι → Measure ℂ} [∀ i j, IsProbabilityMeasure (μ i j)]
    {e : ι → ι → ℂ → ℂ} {V k : Profile ι}
    (H : ∀ i, RowFourthControls (μ i) (e i) i (V i) (k i))
    (hZ : 0 < Matrix.permanent V) :
    (∑ p : Fin 4 → Equiv.Perm ι,
      ‖∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))‖) ≤
      Matrix.permanent V ^ 2 * pairCycleExpectation V (fun i => (H i).variance_nonneg) hZ k := by
  classical
  let f := fun p : Fin 4 → Equiv.Perm ι =>
    ‖∫ x, fourPermutationValue e p x ∂Measure.pi (fun i => Measure.pi (μ i))‖
  have he : (∑ p, f p) = ∑ p : EvenPermutationQuadruples ι, f p.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter EvenPermutationQuadruple)
      (p := EvenPermutationQuadruple) (F := evenPermutationQuadruples_fintype ι) (fun p => by simp) f]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs with hp
    · rfl
    · simp only [f, non_even_fourPermutationValue_integral_zero H p hp, norm_zero]
  change (∑ p, f p) ≤ _
  rw [he]
  apply (Finset.sum_le_sum (fun p _ => even_fourPermutationValue_integral_bound H p)).trans
  exact even_quadruple_weight_sum_bound V k (fun i => (H i).variance_nonneg) hZ (fun i => (H i).fourthRatio_nonneg)

end EllipticLaw.Section4
