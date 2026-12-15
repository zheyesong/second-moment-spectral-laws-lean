module

public import EllipticLaw.Section4.PriorityMeanIdentities

/-! # Cauchy--Schwarz and the square-root error in Lemma 4.7 -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def profileFrobeniusNorm (A : Profile ι) : ℝ := Real.sqrt (profileFrobeniusSq A)

theorem profileFrobeniusNorm_nonneg (A : Profile ι) : 0 ≤ profileFrobeniusNorm A :=
  Real.sqrt_nonneg _

theorem profileFrobeniusNorm_sq (A : Profile ι) : profileFrobeniusNorm A ^ 2 = profileFrobeniusSq A :=
  Real.sq_sqrt (profileFrobeniusSq_nonneg A)

theorem profile_cauchy_schwarz (A B : Profile ι) :
    (∑ i, ∑ j, A i j * B i j) ≤ profileFrobeniusNorm A * profileFrobeniusNorm B := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : ι × ι => A p.1 p.2) (fun p : ι × ι => B p.1 p.2)
  simpa only [Fintype.sum_prod_type, profileFrobeniusNorm, profileFrobeniusSq] using hh

theorem profile_abs_cauchy_schwarz (A B : Profile ι) :
    (∑ i, ∑ j, A i j * |B i j|) ≤ profileFrobeniusNorm A * profileFrobeniusNorm B := by
  have hh := profile_cauchy_schwarz A (fun i j => |B i j|)
  simpa only [profileFrobeniusNorm, profileFrobeniusSq, sq_abs] using hh

theorem weighted_sqrt_quotient_bound {r a b v δ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hδ : 0 < δ) (hra : r * a ≤ v / δ) :
    r * Real.sqrt (a / (b + δ)) ≤ Real.sqrt (r * v) / δ := by
  apply (le_div_iff₀ hδ).mpr
  apply Real.le_sqrt_of_sq_le
  have hd : 0 < b + δ := by linarith
  have hs := Real.sq_sqrt (div_nonneg ha hd.le)
  have hrv : r * a * δ ≤ v := (le_div_iff₀ hδ).mp hra
  have hmul := mul_le_mul_of_nonneg_left hrv (mul_nonneg hr hδ.le)
  have hextra : r * v * δ ≤ r * v * (b + δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr hv)
  have hsq : ((r * Real.sqrt (a / (b + δ))) * δ) ^ 2 =
      r ^ 2 * δ ^ 2 * (a / (b + δ)) := by
    calc
      _ = r ^ 2 * δ ^ 2 * (Real.sqrt (a / (b + δ))) ^ 2 := by ring
      _ = _ := by rw [hs]
  rw [hsq, ← mul_div_assoc]
  apply (div_le_iff₀ hd).mpr
  nlinarith

theorem prioritySelectedMean_row_sq_bound (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ}
    (hδ : 0 < δ) (i : ι) :
    activityProbability P i * prioritySelectedMean P δ i ≤
      (∑ j, activeEdgeMarginal P i j ^ 2) / δ := by
  rw [prioritySelectedMean_edge_formula, Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_left (sq_nonneg _) hδ
    (by linarith [(activityProbability_mem_unit P j).1])

theorem priority_sqrt_error_bound (P : FiniteLaw (Equiv.Perm ι)) {δ : ℝ} (hδ : 0 < δ) :
    (∑ i, activityProbability P i * Real.sqrt
      (prioritySelectedMean P δ i / (prioritySupportMean P δ i + δ))) ≤
        Real.sqrt (Fintype.card ι : ℝ) * profileFrobeniusNorm (activeEdgeMarginal P) / δ := by
  have hrow (i : ι) := weighted_sqrt_quotient_bound (activityProbability_mem_unit P i).1
    (prioritySelectedMean_nonneg P hδ i) (prioritySupportMean_nonneg P hδ i)
    (Finset.sum_nonneg (fun j _ => sq_nonneg (activeEdgeMarginal P i j))) hδ
    (prioritySelectedMean_row_sq_bound P hδ i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun i => (activityProbability_mem_unit P i).1)
    (fun i => Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (activeEdgeMarginal P i j)))
  have hri : (∑ i, activityProbability P i) ≤ (Fintype.card ι : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (activityProbability_mem_unit P i).2)
  have hmul := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hri)
    (profileFrobeniusNorm_nonneg (activeEdgeMarginal P))
  have hsqrt (i : ι) : Real.sqrt (activityProbability P i * ∑ j, activeEdgeMarginal P i j ^ 2) =
      Real.sqrt (activityProbability P i) * Real.sqrt (∑ j, activeEdgeMarginal P i j ^ 2) :=
    Real.sqrt_mul (activityProbability_mem_unit P i).1 _
  simp_rw [hsqrt] at hsum
  rw [← Finset.sum_div] at hsum
  exact hsum.trans (div_le_div_of_nonneg_right (hcs.trans hmul) hδ.le)

end EllipticLaw.Section4
