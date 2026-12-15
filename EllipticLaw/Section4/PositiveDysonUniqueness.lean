module

public import EllipticLaw.Section4.PositiveDysonExistence

/-! # Uniqueness of the positive finite Dyson solution -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositiveDysonSolution.denominator_pos_nonneg {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : 0 < D.denominator i :=
  add_pos_of_nonneg_of_pos (hq i) (mul_pos (dysonG_pos hS D.v_pos hη i) (dysonL_pos hS D.u_pos hη i))

theorem PositiveDysonSolution.v_l {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) :
    D.v i * dysonL S D.u η i =
      (dysonG S D.v η i * dysonL S D.u η i) / D.denominator i := by
  rw [D.v_eq i]
  change (dysonG S D.v η i / D.denominator i) * dysonL S D.u η i = _
  ring

theorem PositiveDysonSolution.u_le_inv_height {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : D.u i ≤ 1 / η := by
  have hd := D.denominator_pos_nonneg hS hq hη i
  have hug : D.u i * dysonG S D.v η i ≤ 1 := by
    rw [D.u_g]
    apply (div_le_one hd).mpr
    exact le_add_of_nonneg_left (hq i)
  have hg : η ≤ dysonG S D.v η i :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (D.v_pos j).le))
  apply (le_div_iff₀ hη).mpr
  nlinarith [D.u_pos i]

theorem PositiveDysonSolution.v_le_inv_height {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : D.v i ≤ 1 / η := by
  have hd := D.denominator_pos_nonneg hS hq hη i
  have hvl : D.v i * dysonL S D.u η i ≤ 1 := by
    rw [D.v_l]
    apply (div_le_one hd).mpr
    exact le_add_of_nonneg_left (hq i)
  have hl : η ≤ dysonL S D.u η i :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (D.u_pos j).le))
  apply (le_div_iff₀ hη).mpr
  nlinarith [D.v_pos i]

def PositiveDysonSolution.logCoordinates {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) : Bool × ι → ℝ :=
  fun p => if p.1 then Real.log (D.v p.2) else Real.log (D.u p.2)

theorem PositiveDysonSolution.logCoordinates_mem {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) : D.logCoordinates ∈ dysonLogBoxSet ι η := by
  rintro ⟨c, i⟩
  cases c
  · change Real.log (D.u i) ≤ -Real.log η
    have hh := Real.log_le_log (D.u_pos i) (D.u_le_inv_height hS hq hη i)
    simpa only [Real.log_div one_ne_zero hη.ne', Real.log_one, zero_sub] using hh
  · change Real.log (D.v i) ≤ -Real.log η
    have hh := Real.log_le_log (D.v_pos i) (D.v_le_inv_height hS hq hη i)
    simpa only [Real.log_div one_ne_zero hη.ne', Real.log_one, zero_sub] using hh

theorem PositiveDysonSolution.logCoordinates_g {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) :
    dysonLogG S η D.logCoordinates i = Real.log (dysonG S D.v η i) := by
  simp only [dysonLogG, dampedLogSum, PositiveDysonSolution.logCoordinates, if_true, Real.exp_log (D.v_pos _)]
  rfl

theorem PositiveDysonSolution.logCoordinates_l {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) :
    dysonLogL S η D.logCoordinates i = Real.log (dysonL S D.u η i) := by
  simp only [dysonLogL, dampedLogSum, PositiveDysonSolution.logCoordinates, Bool.false_eq_true, if_false,
    Real.exp_log (D.u_pos _)]
  rfl

theorem PositiveDysonSolution.logCoordinates_fixed {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) : dysonLogMap S q η D.logCoordinates = D.logCoordinates := by
  funext ⟨c, i⟩
  have hg := dysonG_pos hS D.v_pos hη i
  have hl := dysonL_pos hS D.u_pos hη i
  cases c
  · change logReciprocalUpdate (q i) (dysonLogG S η D.logCoordinates i) (dysonLogL S η D.logCoordinates i) = Real.log (D.u i)
    rw [D.logCoordinates_g, D.logCoordinates_l]
    apply Real.exp_injective
    rw [exp_logReciprocalUpdate (hq i), Real.exp_log hg, Real.exp_log hl, Real.exp_log (D.u_pos i)]
    exact (D.u_eq i).symm
  · change logReciprocalUpdate (q i) (dysonLogL S η D.logCoordinates i) (dysonLogG S η D.logCoordinates i) = Real.log (D.v i)
    rw [D.logCoordinates_l, D.logCoordinates_g]
    apply Real.exp_injective
    rw [exp_logReciprocalUpdate (hq i), Real.exp_log hl, Real.exp_log hg, Real.exp_log (D.v_pos i)]
    simpa only [mul_comm] using (D.v_eq i).symm

theorem dysonLogMap_fixedPoint_unique (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η)
    {a b : Bool × ι → ℝ} (ha : a ∈ dysonLogBoxSet ι η) (hb : b ∈ dysonLogBoxSet ι η)
    (hfa : dysonLogMap S q η a = a) (hfb : dysonLogMap S q η b = b) : a = b := by
  have hh := dysonLogMap_dist_bound S q hS hq hη a b ha hb
  rw [hfa, hfb] at hh
  have hk := dampedLogFactor_lt_one (B := -Real.log η) hη (dysonProfileMass_nonneg S hS)
  have hd : dist a b = 0 := by nlinarith [dist_nonneg (x := a) (y := b)]
  exact dist_eq_zero.mp hd

@[ext] theorem PositiveDysonSolution.ext {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    {D E : PositiveDysonSolution S q η} (hu : D.u = E.u) (hv : D.v = E.v) : D = E := by
  cases D
  cases E
  cases hu
  cases hv
  rfl

theorem PositiveDysonSolution.unique {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D E : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) : D = E := by
  have he := dysonLogMap_fixedPoint_unique S q hS hq hη (D.logCoordinates_mem hS hq hη)
    (E.logCoordinates_mem hS hq hη) (D.logCoordinates_fixed hS hq hη) (E.logCoordinates_fixed hS hq hη)
  apply PositiveDysonSolution.ext
  · funext i
    have hh := congrArg Real.exp (congrFun he (false, i))
    simpa only [PositiveDysonSolution.logCoordinates, Bool.false_eq_true, if_false,
      Real.exp_log (D.u_pos i), Real.exp_log (E.u_pos i)] using hh
  · funext i
    have hh := congrArg Real.exp (congrFun he (true, i))
    simpa only [PositiveDysonSolution.logCoordinates, if_true,
      Real.exp_log (D.v_pos i), Real.exp_log (E.v_pos i)] using hh

end EllipticLaw.Section4
