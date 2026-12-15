module

public import EllipticLaw.Section4.DysonActivityStability
public import EllipticLaw.Section4.DysonRescalingRate

/-! # The finite Dyson variance-rescaling estimate (4.24) at positive height -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finiteDysonPotential_rescaling_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) {η : ℝ} (hη : 0 < η) :
    0 ≤ finiteDysonPotential S q hS hq hη -
      finiteDysonPotential (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) hq hη ∧
    finiteDysonPotential S q hS hq hη -
      finiteDysonPotential (rescaleProfile S r c) q (rescaleProfile_nonneg S hS r c) hq hη ≤ rescalingTotal r c := by
  let P := fun t : ℝ => rescaleProfile S (fun i => t * r i) (fun j => t * c j)
  have hP (t : ℝ) : ∀ i j, 0 ≤ P t i j := rescaleProfile_nonneg S hS _ _
  let D := fun t => canonicalPositiveDysonSolution (P t) q (hP t) hq hη
  let F := fun t => -finiteDysonPotential (P t) q (hP t) hq hη
  let f := fun t => dysonRescalingRate (D t) r c
  have hPc (t : ℝ) : ContDiffAt ℝ 1 P t := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    unfold P rescaleProfile
    fun_prop
  have hPd (t : ℝ) (i j : ι) : HasDerivAt (fun s => P s i j) (-(r i + c j) * P t i j) t := by
    have hh := ((((hasDerivAt_id t).mul_const (r i)).add ((hasDerivAt_id t).mul_const (c j))).neg.exp).mul_const (S i j)
    simp only [id_eq, one_mul] at hh
    change HasDerivAt (fun s => Real.exp (-(s * r i + s * c j)) * S i j)
      (Real.exp (-(t * r i + t * c j)) * -(r i + c j) * S i j) t at hh
    convert hh using 1
    · rfl
    · dsimp only [P, rescaleProfile]
      ring
  have hrate (t : ℝ) : (∑ i, ∑ j, (D t).u i * (D t).v j * (-(r i + c j) * P t i j)) = -f t := by
    have ht (i j : ι) : (D t).u i * (D t).v j * (-(r i + c j) * P t i j) =
        -((r i + c j) * P t i j * (D t).u i * (D t).v j) := by ring
    simp only [ht, Finset.sum_neg_distrib, f, dysonRescalingRate]
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have hh := finiteDysonPotential_hasDerivAt_path P (fun _ => q) (fun _ => η)
      hP (fun _ => hq) (fun _ => hη) (hPc t) contDiffAt_const contDiffAt_const
      (fun i j => -(r i + c j) * P t i j) (fun _ => 0) 0
      (hPd t) (fun i => hasDerivAt_const t (q i)) (hasDerivAt_const t η)
    have hh' := hh.neg
    simp only [zero_div, Finset.sum_const_zero, zero_add, zero_mul, add_zero] at hh'
    change HasDerivAt F (-(∑ i, ∑ j, (D t).u i * (D t).v j * (-(r i + c j) * P t i j))) t at hh'
    rw [hrate, neg_neg] at hh'
    exact hh'
  have hh := unit_interval_increment_bounds F f (fun t _ => hF t)
    (fun t _ => dysonRescalingRate_bounds (D t) (hP t) hq hη r c hr hc)
  have hP0 : P 0 = S := by
    ext i j
    simp only [P, rescaleProfile, zero_mul, zero_add, neg_zero, Real.exp_zero, one_mul]
  have hP1 : P 1 = rescaleProfile S r c := by
    ext i j
    simp only [P, rescaleProfile, one_mul]
  change 0 ≤ -finiteDysonPotential (P 1) q (hP 1) hq hη - -finiteDysonPotential (P 0) q (hP 0) hq hη ∧
    -finiteDysonPotential (P 1) q (hP 1) hq hη - -finiteDysonPotential (P 0) q (hP 0) hq hη ≤ rescalingTotal r c at hh
  simp only [hP0, hP1] at hh
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

end EllipticLaw.Section4
