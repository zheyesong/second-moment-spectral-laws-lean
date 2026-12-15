module

public import EllipticLaw.Appendix.ProfileBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Appendix A.2: independent Bernoulli sampling of vertex subsets -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

variable {ι : Type*} [Fintype ι]

def subsetSamplingMeasure (p : unitInterval) : Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => bernoulliMeasure true false p)

instance subsetSamplingProbability (p : unitInterval) : IsProbabilityMeasure (subsetSamplingMeasure (ι := ι) p) := by
  unfold subsetSamplingMeasure
  infer_instance

def bernoulliBit (b : Bool) : ℝ := if b then 1 else 0

def sampledMass (a : ι → ℝ) (ω : ι → Bool) : ℝ := ∑ i, a i * bernoulliBit (ω i)

def sampledSubset (ω : ι → Bool) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ω i = true)

theorem sampledMass_eq_sum_subset (a : ι → ℝ) (ω : ι → Bool) :
    sampledMass a ω = ∑ i ∈ sampledSubset ω, a i := by
  classical
  unfold sampledMass sampledSubset
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases ω i <;> simp [bernoulliBit]

theorem integral_weighted_bernoulliBit (p : unitInterval) (a : ℝ) :
    (∫ b, a * bernoulliBit b ∂bernoulliMeasure true false p) = a * p := by
  rw [integral_bernoulliMeasure]
  simp [bernoulliBit, mul_comm]

theorem variance_weighted_bernoulliBit (p : unitInterval) (a : ℝ) :
    variance (fun b => a * bernoulliBit b) (bernoulliMeasure true false p) =
      a ^ 2 * (p : ℝ) * (1 - p) := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
    integral_weighted_bernoulliBit, integral_bernoulliMeasure]
  simp only [bernoulliBit, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_zero, smul_eq_mul]
  ring

theorem integral_sampled_coordinate (p : unitInterval) (a : ℝ) (i : ι) :
    (∫ ω : ι → Bool, a * bernoulliBit (ω i) ∂subsetSamplingMeasure p) = a * p := by
  have h := integral_comp_eval (μ := fun _ : ι => bernoulliMeasure true false p)
    (i := i) (f := fun b : Bool => a * bernoulliBit b)
    (measurable_of_finite _).aestronglyMeasurable
  exact h.trans (integral_weighted_bernoulliBit p a)

theorem integral_sampledMass (p : unitInterval) (a : ι → ℝ) :
    (∫ ω, sampledMass a ω ∂subsetSamplingMeasure p) = (p : ℝ) * ∑ i, a i := by
  unfold sampledMass
  rw [integral_finsetSum]
  · simp_rw [integral_sampled_coordinate]
    rw [← Finset.sum_mul, mul_comm]
  · intro i _
    exact (MemLp.of_discrete (p := (1 : ENNReal))).integrable (by norm_num)

theorem variance_sampledMass (p : unitInterval) (a : ι → ℝ) :
    variance (sampledMass a) (subsetSamplingMeasure p) =
      (p : ℝ) * (1 - p) * ∑ i, a i ^ 2 := by
  have h := variance_sum_pi (μ := fun _ : ι => bernoulliMeasure true false p)
    (X := fun i b => a i * bernoulliBit b) (fun _ => MemLp.of_discrete)
  have he : (∑ i, fun ω : ι → Bool => a i * bernoulliBit (ω i)) = sampledMass a := by
    funext ω
    simp only [Finset.sum_apply, sampledMass]
  rw [he] at h
  change variance (sampledMass a) (subsetSamplingMeasure p) = _ at h
  rw [h]
  simp_rw [variance_weighted_bernoulliBit]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sampledMass_chebyshev (p : unitInterval) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (subsetSamplingMeasure p).real {ω | δ ≤ |sampledMass a ω - (p : ℝ) * ∑ i, a i|} ≤
      (p : ℝ) * (1 - p) * (∑ i, a i ^ 2) / δ ^ 2 := by
  have h := meas_ge_le_variance_div_sq
    (μ := subsetSamplingMeasure p) (X := sampledMass a) MemLp.of_discrete hδ
  rw [integral_sampledMass, variance_sampledMass] at h
  have hb : 0 ≤ (p : ℝ) * (1 - p) * (∑ i, a i ^ 2) / δ ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (sq_nonneg _)
  exact (ENNReal.toReal_mono (by finiteness) h).trans_eq (ENNReal.toReal_ofReal hb)

theorem sampledMass_const (p : ℝ) (ω : ι → Bool) :
    sampledMass (fun _ : ι => p) ω = p * (sampledSubset ω).card := by
  rw [sampledMass_eq_sum_subset]
  simp [mul_comm]

theorem sampled_row_probability_bound (p : unitInterval) (S : Profile ι) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ i j, S i j ≤ ε) {δ : ℝ} (hδ : 0 < δ) (i : ι) :
    (subsetSamplingMeasure p).real {ω | δ ≤ |(∑ j ∈ sampledSubset ω, S i j) - (p : ℝ)|} ≤ ε / δ ^ 2 := by
  have h := sampledMass_chebyshev p (fun j => S i j) hδ
  rw [hS.row_sum i, mul_one] at h
  simp_rw [sampledMass_eq_sum_subset] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hp : (p : ℝ) * (1 - p) ≤ 1 := by nlinarith [p.property.1, p.property.2]
  calc
    _ ≤ (p : ℝ) * (1 - p) * ε :=
      mul_le_mul_of_nonneg_left (row_sum_sq_le hS hε i)
        (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2))
    _ ≤ ε := by nlinarith

end EllipticLaw
