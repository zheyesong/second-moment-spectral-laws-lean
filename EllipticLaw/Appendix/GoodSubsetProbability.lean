module

public import EllipticLaw.Appendix.BernoulliSubsets
public import EllipticLaw.Appendix.FiniteEventCounts

/-! # Appendix A.2: most sampled subsets have few bad rows -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [Nonempty ι]

set_option backward.isDefEq.respectTransparency false

def badRowFraction (S : Profile ι) (p : unitInterval) (δ : ℝ) (ω : ι → Bool) : ℝ :=
  finiteEventCount (fun i ω => δ ≤ |(∑ j ∈ sampledSubset ω, S i j) - (p : ℝ)|) ω / Fintype.card ι

omit [Nonempty ι] in
theorem badRowFraction_nonneg (S : Profile ι) (p : unitInterval) (δ : ℝ) (ω : ι → Bool) :
    0 ≤ badRowFraction S p δ ω := div_nonneg (finiteEventCount_nonneg _ _) (Nat.cast_nonneg _)

theorem badRowFraction_probability_bound (p : unitInterval) (S : Profile ι)
    (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    (subsetSamplingMeasure p).real {ω | β ≤ badRowFraction S p δ ω} ≤ ε / (δ ^ 2 * β) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := subsetSamplingMeasure p) (f := badRowFraction S p δ)
    (Filter.Eventually.of_forall (badRowFraction_nonneg S p δ))
    (memLp_one_iff_integrable.mp MemLp.of_discrete) β
  have he : (∫ ω, badRowFraction S p δ ω ∂subsetSamplingMeasure p) ≤ ε / δ ^ 2 := by
    unfold badRowFraction
    rw [integral_div, integral_finiteEventCount]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum
      (fun i _ => sampled_row_probability_bound p S hS hε₀ hε hδ i)) hn.le).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [← div_div]
  apply (le_div_iff₀ hβ).mpr
  simpa only [mul_comm] using h.trans he

theorem sampled_card_probability_bound (p : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    (subsetSamplingMeasure (ι := ι) p).real
      {ω | δ ≤ |((sampledSubset ω).card : ℝ) / Fintype.card ι - (p : ℝ)|} ≤
      1 / ((Fintype.card ι : ℝ) * δ ^ 2) := by
  classical
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
  have hmean : (p : ℝ) * (∑ _ : ι, 1 / (Fintype.card ι : ℝ)) = p := by simp [hn]
  have hsq : (∑ _ : ι, (1 / (Fintype.card ι : ℝ)) ^ 2) = (1 : ℝ) / Fintype.card ι := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have h := sampledMass_chebyshev p (fun _ : ι => 1 / Fintype.card ι) hδ
  simp_rw [sampledMass_const, one_div_mul_eq_div, hmean, hsq] at h
  apply h.trans
  have hp : (p : ℝ) * (1 - p) ≤ 1 := by nlinarith [p.property.1, p.property.2]
  have hpos : 0 ≤ 1 / (Fintype.card ι : ℝ) / δ ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right hp hpos
  convert! hm using 1 <;> ring

def goodSample (S : Profile ι) (p : unitInterval) (δ β : ℝ) : Set (ι → Bool) :=
  {ω | badRowFraction S p δ ω < β ∧
    |((sampledSubset ω).card : ℝ) / Fintype.card ι - (p : ℝ)| < δ}

theorem goodSample_probability_lower (p : unitInterval) (S : Profile ι)
    (hS : SymmetricStochastic S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε)
    {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    1 - ε / (δ ^ 2 * β) - 1 / ((Fintype.card ι : ℝ) * δ ^ 2) ≤
      (subsetSamplingMeasure p).real (goodSample S p δ β) := by
  classical
  let B : Set (ι → Bool) := {ω | β ≤ badRowFraction S p δ ω}
  let C : Set (ι → Bool) :=
    {ω | δ ≤ |((sampledSubset ω).card : ℝ) / Fintype.card ι - (p : ℝ)|}
  have he : goodSample S p δ β = (B ∪ C)ᶜ := by
    ext ω
    simp [goodSample, B, C, not_le]
  rw [he, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hb := badRowFraction_probability_bound p S hS hε₀ hε hδ hβ
  have hc := sampled_card_probability_bound (ι := ι) p hδ
  have hu := measureReal_union_le (μ := subsetSamplingMeasure p) B C
  dsimp [B, C] at hu
  linarith

end EllipticLaw
