module

public import EllipticLaw.Basic

/-!
# Appendix A.1: finite logarithmic partition interpolation

Differentiating a positive finite exponential partition gives the weighted
average of its logarithmic activities. Marked-feature probabilities express
that derivative as a sum of cycle inclusion weights.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {Ω : Type*} [Fintype Ω]

def expPartition (b L : Ω → ℝ) (t : ℝ) : ℝ := ∑ ω, b ω * Real.exp (t * L ω)

def expPartitionSlope (b L : Ω → ℝ) (t : ℝ) : ℝ :=
  (∑ ω, b ω * Real.exp (t * L ω) * L ω) / expPartition b L t

def partitionProbability (b L : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  b ω * Real.exp (t * L ω) / expPartition b L t

theorem hasDerivAt_expPartition (b L : Ω → ℝ) (t : ℝ) :
    HasDerivAt (expPartition b L) (∑ ω, b ω * Real.exp (t * L ω) * L ω) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun ω _ => (((hasDerivAt_id t).mul_const (L ω)).exp).const_mul (b ω))
  simp only [id_eq, one_mul] at h
  convert! h using 1
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem hasDerivAt_log_expPartition (b L : Ω → ℝ) (t : ℝ) (hZ : expPartition b L t ≠ 0) :
    HasDerivAt (fun u => Real.log (expPartition b L u)) (expPartitionSlope b L t) t :=
  (hasDerivAt_expPartition b L t).log hZ

theorem partitionProbability_nonneg (b L : Ω → ℝ) (hb : ∀ ω, 0 ≤ b ω)
    (t : ℝ) (hZ : 0 < expPartition b L t) (ω : Ω) : 0 ≤ partitionProbability b L t ω :=
  div_nonneg (mul_nonneg (hb ω) (Real.exp_pos _).le) hZ.le

theorem sum_partitionProbability (b L : Ω → ℝ) (t : ℝ) (hZ : expPartition b L t ≠ 0) :
    (∑ ω, partitionProbability b L t ω) = 1 := by
  unfold partitionProbability
  rw [← Finset.sum_div]
  exact div_self hZ

theorem expPartitionSlope_eq_average (b L : Ω → ℝ) (t : ℝ) :
    expPartitionSlope b L t = ∑ ω, partitionProbability b L t ω * L ω := by
  unfold expPartitionSlope partitionProbability
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  ring

section Features

variable {C : Type*} [Fintype C] [DecidableEq C]

def featureLogSum (features : Ω → Finset C) (ℓ : C → ℝ) (ω : Ω) : ℝ :=
  ∑ c ∈ features ω, ℓ c

def featureProbability (b L : Ω → ℝ) (features : Ω → Finset C) (t : ℝ) (c : C) : ℝ :=
  ∑ ω, if c ∈ features ω then partitionProbability b L t ω else 0

theorem finite_feature_average (p : Ω → ℝ) (features : Ω → Finset C) (ℓ : C → ℝ) :
    (∑ ω, p ω * featureLogSum features ℓ ω) =
      ∑ c, ℓ c * ∑ ω, if c ∈ features ω then p ω else 0 := by
  classical
  have hs (ω : Ω) : featureLogSum features ℓ ω =
      ∑ c, if c ∈ features ω then ℓ c else 0 := (Fintype.sum_ite_mem _ _).symm
  simp_rw [hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : c ∈ features ω <;> simp [hc, mul_comm]

theorem finite_feature_average_filtered (p : Ω → ℝ) (features : Ω → Finset C)
    (ℓ : C → ℝ) (Q : C → Prop) [DecidablePred Q] :
    (∑ c ∈ Finset.univ.filter Q, ℓ c * ∑ ω, if c ∈ features ω then p ω else 0) =
      ∑ ω, p ω * ∑ c ∈ (features ω).filter Q, ℓ c := by
  classical
  have h := finite_feature_average p features (fun c => if Q c then ℓ c else 0)
  simp only [featureLogSum, Finset.sum_filter] at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : Q c <;> simp [hc]

omit [Fintype C] in
theorem featureProbability_nonneg (b L : Ω → ℝ) (hb : ∀ ω, 0 ≤ b ω)
    (features : Ω → Finset C) (t : ℝ) (hZ : 0 < expPartition b L t) (c : C) :
    0 ≤ featureProbability b L features t c := by
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact partitionProbability_nonneg b L hb t hZ ω
  · exact le_rfl

theorem expPartitionSlope_eq_features (b : Ω → ℝ) (features : Ω → Finset C) (ℓ : C → ℝ) (t : ℝ) :
    expPartitionSlope b (featureLogSum features ℓ) t =
      ∑ c, ℓ c * featureProbability b (featureLogSum features ℓ) features t c := by
  rw [expPartitionSlope_eq_average]
  exact finite_feature_average _ features ℓ

theorem abs_expPartitionSlope_le_features (b : Ω → ℝ) (hb : ∀ ω, 0 ≤ b ω)
    (features : Ω → Finset C) (ℓ : C → ℝ) (t : ℝ)
    (hZ : 0 < expPartition b (featureLogSum features ℓ) t) :
    |expPartitionSlope b (featureLogSum features ℓ) t| ≤
      ∑ c, |ℓ c| * featureProbability b (featureLogSum features ℓ) features t c := by
  rw [expPartitionSlope_eq_features]
  calc
    _ ≤ ∑ c, |ℓ c * featureProbability b (featureLogSum features ℓ) features t c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [abs_mul, abs_of_nonneg (featureProbability_nonneg b _ hb features t hZ c)]

end Features

theorem probability_average_abs_le (p H : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) {M : ℝ} (hH : ∀ ω, |H ω| ≤ M) :
    |∑ ω, p ω * H ω| ≤ M := by
  calc
    _ ≤ ∑ ω, |p ω * H ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω, p ω * |H ω| := by simp only [abs_mul, abs_of_nonneg (hp _)]
    _ ≤ ∑ ω, p ω * M := Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hH ω) (hp ω))
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem probability_average_le (p H : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) {M : ℝ} (hH : ∀ ω, H ω ≤ M) :
    (∑ ω, p ω * H ω) ≤ M := by
  calc
    _ ≤ ∑ ω, p ω * M := Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hH ω) (hp ω))
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Integrating a uniform logarithmic derivative bound over `[0,1]`. -/
theorem log_expPartition_difference_bound (b L : Ω → ℝ) {M : ℝ}
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, expPartition b L t ≠ 0)
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, |expPartitionSlope b L t| ≤ M) :
    |Real.log (expPartition b L 1) - Real.log (expPartition b L 0)| ≤ M := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hasDerivAt_log_expPartition b L t (hZ t ht)).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht)
  simpa only [Real.norm_eq_abs] using h

end EllipticLaw
