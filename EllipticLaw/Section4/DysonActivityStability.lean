module

public import EllipticLaw.Section4.IntervalDerivativeBounds

/-! # The finite Dyson activity comparison (4.23) at positive height -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logActivityPath (q L : ι → ℝ) (t : ℝ) (i : ι) : ℝ := q i * Real.exp (t * L i)

theorem PositiveDysonSolution.activity_derivative_bounds {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i) :
    0 ≤ (∑ i, (q i * L i) / D.denominator i) ∧
      (∑ i, (q i * L i) / D.denominator i) ≤ ∑ i, L i := by
  have ht (i : ι) : 0 ≤ q i * L i / D.denominator i ∧ q i * L i / D.denominator i ≤ L i := by
    have hd := D.denominator_pos_nonneg hS hq hη i
    have hqd : q i ≤ D.denominator i := le_add_of_nonneg_right
      (mul_nonneg (dysonG_pos hS D.v_pos hη i).le (dysonL_pos hS D.u_pos hη i).le)
    refine ⟨div_nonneg (mul_nonneg (hq i) (hL i)) hd.le, ?_⟩
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_left hqd (hL i)]
  exact ⟨Finset.sum_nonneg (fun i _ => (ht i).1), Finset.sum_le_sum (fun i _ => (ht i).2)⟩

theorem finiteDysonPotential_activity_exp_bounds (S : Profile ι) (q L : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hL : ∀ i, 0 ≤ L i)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ finiteDysonPotential S (fun i => q i * Real.exp (L i)) hS (fun i => mul_nonneg (hq i).le (Real.exp_pos _).le) hη -
        finiteDysonPotential S q hS (fun i => (hq i).le) hη ∧
      finiteDysonPotential S (fun i => q i * Real.exp (L i)) hS (fun i => mul_nonneg (hq i).le (Real.exp_pos _).le) hη -
        finiteDysonPotential S q hS (fun i => (hq i).le) hη ≤ ∑ i, L i := by
  let Q := logActivityPath q L
  have hQ (t : ℝ) (i : ι) : 0 ≤ Q t i := mul_nonneg (hq i).le (Real.exp_pos _).le
  let D := fun t => canonicalPositiveDysonSolution S (Q t) hS (hQ t) hη
  let F := fun t => finiteDysonPotential S (Q t) hS (hQ t) hη
  let f := fun t => ∑ i, (Q t i * L i) / (D t).denominator i
  have hQc (t : ℝ) : ContDiffAt ℝ 1 Q t := by
    apply contDiffAt_pi.mpr
    intro i
    unfold Q logActivityPath
    fun_prop
  have hQd (t : ℝ) (i : ι) : HasDerivAt (fun s => Q s i) (Q t i * L i) t := by
    have hh := (((hasDerivAt_id t).mul_const (L i)).exp).const_mul (q i)
    simp only [id_eq, one_mul] at hh
    convert hh using 1
    · rfl
    · dsimp only [Q, logActivityPath]
      ring
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have hh := finiteDysonPotential_hasDerivAt_path (fun _ => S) Q (fun _ => η)
      (fun _ => hS) hQ (fun _ => hη) contDiffAt_const (hQc t) contDiffAt_const
      (fun _ _ => 0) (fun i => Q t i * L i) 0
      (fun i j => hasDerivAt_const t (S i j)) (hQd t) (hasDerivAt_const t η)
    simpa only [mul_zero, Finset.sum_const_zero, zero_mul, add_zero] using hh
  have hh := unit_interval_increment_bounds F f (fun t _ => hF t)
    (fun t _ => (D t).activity_derivative_bounds hS (hQ t) hη L hL)
  have hQ0 : Q 0 = q := by funext i; simp only [Q, logActivityPath, zero_mul, Real.exp_zero, mul_one]
  have hQ1 : Q 1 = fun i => q i * Real.exp (L i) := by funext i; simp only [Q, logActivityPath, one_mul]
  change 0 ≤ finiteDysonPotential S (Q 1) hS (hQ 1) hη - finiteDysonPotential S (Q 0) hS (hQ 0) hη ∧
    finiteDysonPotential S (Q 1) hS (hQ 1) hη - finiteDysonPotential S (Q 0) hS (hQ 0) hη ≤ ∑ i, L i at hh
  simpa only [hQ0, hQ1] using hh

theorem finiteDysonPotential_activity_ratio_bounds (S : Profile ι) (q q' : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hqq : ∀ i, q i ≤ q' i)
    {η : ℝ} (hη : 0 < η) :
    0 ≤ finiteDysonPotential S q' hS (fun i => (hq i).le.trans (hqq i)) hη -
        finiteDysonPotential S q hS (fun i => (hq i).le) hη ∧
      finiteDysonPotential S q' hS (fun i => (hq i).le.trans (hqq i)) hη -
        finiteDysonPotential S q hS (fun i => (hq i).le) hη ≤ ∑ i, Real.log (q' i / q i) := by
  let L := fun i => Real.log (q' i / q i)
  have hL (i : ι) : 0 ≤ L i := Real.log_nonneg ((one_le_div (hq i)).mpr (hqq i))
  have hh := finiteDysonPotential_activity_exp_bounds S q L hS hq hL hη
  have he : (fun i => q i * Real.exp (L i)) = q' := by
    funext i
    rw [Real.exp_log (div_pos ((hq i).trans_le (hqq i)) (hq i))]
    field_simp [(hq i).ne']
  simpa only [he] using hh

end EllipticLaw.Section4
