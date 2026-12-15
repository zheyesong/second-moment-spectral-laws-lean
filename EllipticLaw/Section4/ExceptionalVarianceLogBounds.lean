module
public import EllipticLaw.Section4.FockBrownRescaledRandomComparison
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Logarithmic bounds for exceptional-variance row reductions -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem log_one_add_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + (x + y)) ≤ Real.log (1 + x) + Real.log (1 + y) := by
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 + y := by linarith
  have h := Real.log_le_log (show 0 < 1 + (x + y) by linarith)
    (show 1 + (x + y) ≤ (1 + x) * (1 + y) by nlinarith [mul_nonneg hx hy])
  rwa [Real.log_mul hp.ne' hq.ne'] at h

theorem log_one_add_sum_le_sum_log {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    Real.log (1 + ∑ i ∈ s, x i) ≤ ∑ i ∈ s, Real.log (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (log_one_add_add_le (hx i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg (fun j hj => hx j (Finset.mem_insert_of_mem hj)))).trans
        (add_le_add (le_refl _) (ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))))

theorem log_one_add_div_le_div_log {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (1 + x / δ) ≤ Real.log (1 + x) / δ := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 0 < 1 + x / δ by positivity)
    (show (0 : ℝ) < 1 by norm_num)
    hδ.le (sub_nonneg.mpr hδ1) (show δ + (1 - δ) = 1 by ring)
  have he : δ * (1 + x / δ) + (1 - δ) * 1 = 1 + x := by field_simp <;> ring
  change δ * Real.log (1 + x / δ) + (1 - δ) * Real.log 1 ≤
    Real.log (δ * (1 + x / δ) + (1 - δ) * 1) at h
  rw [he, Real.log_one, mul_zero, add_zero] at h
  exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using h)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def backgroundProfile (S : Profile ι) (E : Finset (ι × ι)) : Profile ι :=
  fun i j => if (i,j) ∈ E then 0 else S i j

def exceptionalRowMass (S : Profile ι) (E : Finset (ι × ι)) (i : ι) : ℝ :=
  ∑ j, if (i,j) ∈ E then S i j else 0

def exceptionalLogCost (S : Profile ι) (E : Finset (ι × ι)) : ℝ :=
  (∑ i, ∑ j, if (i,j) ∈ E then Real.log (1 + S i j) else 0) / Fintype.card ι

theorem exceptionalLogCost_eq_sum_edges (S : Profile ι) (E : Finset (ι × ι)) :
    exceptionalLogCost S E = (∑ p ∈ E, Real.log (1 + S p.1 p.2)) / Fintype.card ι := by
  unfold exceptionalLogCost
  congr 1
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp

def exceptionalRowReduction (S : Profile ι) (E : Finset (ι × ι)) (δ : ℝ) (i : ι) : ℝ :=
  Real.log (1 + exceptionalRowMass S E i / δ)

theorem backgroundProfile_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) (E : Finset (ι × ι)) :
    ∀ i j, 0 ≤ backgroundProfile S E i j := by
  intro i j
  unfold backgroundProfile
  split_ifs <;> simp_all

theorem exceptionalRowMass_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) (E : Finset (ι × ι)) (i : ι) :
    0 ≤ exceptionalRowMass S E i := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs <;> simp_all

theorem exceptionalLogCost_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) (E : Finset (ι × ι)) :
    0 ≤ exceptionalLogCost S E := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact Real.log_nonneg (by linarith [hS i j])
  · exact le_refl _

theorem exceptionalRowReduction_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (E : Finset (ι × ι)) {δ : ℝ} (hδ : 0 < δ) (i : ι) : 0 ≤ exceptionalRowReduction S E δ i :=
  Real.log_nonneg (by linarith [div_nonneg (exceptionalRowMass_nonneg hS E i) hδ.le])

theorem exceptionalRowReduction_cost_bound {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j)
    (E : Finset (ι × ι)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    rescalingCost (exceptionalRowReduction S E δ) (fun _ => 0) ≤ exceptionalLogCost S E / δ := by
  have hrow (i : ι) : exceptionalRowReduction S E δ i ≤
      (∑ j, if (i,j) ∈ E then Real.log (1 + S i j) else 0) / δ := by
    have hm := exceptionalRowMass_nonneg hS E i
    have hs := log_one_add_sum_le_sum_log Finset.univ (fun j => if (i,j) ∈ E then S i j else 0)
      (fun j _ => by split_ifs <;> simp_all)
    have he : (∑ j, Real.log (1 + if (i,j) ∈ E then S i j else 0)) =
        ∑ j, if (i,j) ∈ E then Real.log (1 + S i j) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [he] at hs
    exact (log_one_add_div_le_div_log hm hδ hδ1).trans (div_le_div_of_nonneg_right hs hδ.le)
  have hh := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)) (Nat.cast_nonneg (Fintype.card ι))
  simp only [rescalingCost, rescalingTotal, Finset.sum_const_zero, add_zero, exceptionalLogCost]
  rw [← Finset.sum_div] at hh
  convert hh using 1 <;> ring

end EllipticLaw.Section4
