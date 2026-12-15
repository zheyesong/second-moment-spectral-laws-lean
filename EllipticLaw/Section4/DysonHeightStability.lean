module

public import EllipticLaw.Section4.DysonProfileMonotonicity
public import EllipticLaw.Section4.DysonActivityStability

/-! # Height monotonicity and logarithmic height stability of the finite potential -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositiveDysonSolution.height_rate_bounds {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) :
    0 ≤ η * (∑ i, (D.u i + D.v i)) ∧ η * (∑ i, (D.u i + D.v i)) ≤ 2 * (Fintype.card ι : ℝ) := by
  have hn : 0 ≤ ∑ i, (D.u i + D.v i) := Finset.sum_nonneg (fun i _ => add_nonneg (D.u_pos i).le (D.v_pos i).le)
  refine ⟨mul_nonneg hη.le hn, ?_⟩
  rw [Finset.mul_sum]
  have hrow (i : ι) : η * (D.u i + D.v i) ≤ (2 : ℝ) := by
    have hu := (le_div_iff₀ hη).mp (D.u_le_inv_height hS hq hη i)
    have hv := (le_div_iff₀ hη).mp (D.v_le_inv_height hS hq hη i)
    nlinarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hh

theorem finiteDysonPotential_height_exp_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) :
    0 ≤ finiteDysonPotential S q hS hq (mul_pos hη (Real.exp_pos L)) - finiteDysonPotential S q hS hq hη ∧
      finiteDysonPotential S q hS hq (mul_pos hη (Real.exp_pos L)) - finiteDysonPotential S q hS hq hη ≤
        2 * (Fintype.card ι : ℝ) * L := by
  let H := fun t : ℝ => η * Real.exp (t * L)
  have hH (t : ℝ) : 0 < H t := mul_pos hη (Real.exp_pos _)
  let D := fun t => canonicalPositiveDysonSolution S q hS hq (hH t)
  let F := fun t => finiteDysonPotential S q hS hq (hH t)
  let f := fun t => H t * L * ∑ i, ((D t).u i + (D t).v i)
  have hHc (t : ℝ) : ContDiffAt ℝ 1 H t := by unfold H; fun_prop
  have hHd (t : ℝ) : HasDerivAt H (H t * L) t := by
    have hh := (((hasDerivAt_id t).mul_const L).exp).const_mul η
    simp only [id_eq, one_mul] at hh
    convert hh using 1 <;> (first | rfl | (dsimp only [H]; ring))
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have hh := finiteDysonPotential_hasDerivAt_path (fun _ => S) (fun _ => q) H
      (fun _ => hS) (fun _ => hq) hH contDiffAt_const contDiffAt_const (hHc t)
      (fun _ _ => 0) (fun _ => 0) (H t * L)
      (fun i j => hasDerivAt_const t (S i j)) (fun i => hasDerivAt_const t (q i)) (hHd t)
    simpa only [zero_div, Finset.sum_const_zero, zero_add, mul_zero, add_zero] using hh
  have hfb (t : ℝ) : 0 ≤ f t ∧ f t ≤ 2 * (Fintype.card ι : ℝ) * L := by
    have hh := (D t).height_rate_bounds hS hq (hH t)
    have hm := mul_le_mul_of_nonneg_right hh.2 hL
    have hn := mul_nonneg hh.1 hL
    dsimp only [f]
    constructor <;> nlinarith
  have hh := unit_interval_increment_bounds F f (fun t _ => hF t) (fun t _ => hfb t)
  have hH0 : H 0 = η := by simp only [H, zero_mul, Real.exp_zero, mul_one]
  have hH1 : H 1 = η * Real.exp L := by simp only [H, one_mul]
  change 0 ≤ finiteDysonPotential S q hS hq (hH 1) - finiteDysonPotential S q hS hq (hH 0) ∧
    finiteDysonPotential S q hS hq (hH 1) - finiteDysonPotential S q hS hq (hH 0) ≤
      2 * (Fintype.card ι : ℝ) * L at hh
  simpa only [hH0, hH1] using hh

theorem finiteDysonPotential_height_bounds (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η η' : ℝ} (hη : 0 < η) (hηη : η ≤ η') :
    0 ≤ finiteDysonPotential S q hS hq (hη.trans_le hηη) - finiteDysonPotential S q hS hq hη ∧
      finiteDysonPotential S q hS hq (hη.trans_le hηη) - finiteDysonPotential S q hS hq hη ≤
        2 * (Fintype.card ι : ℝ) * Real.log (η' / η) := by
  have hL := Real.log_nonneg ((one_le_div hη).mpr hηη)
  have hh := finiteDysonPotential_height_exp_bounds S q hS hq hη hL
  have he : η * Real.exp (Real.log (η' / η)) = η' := by
    rw [Real.exp_log (div_pos (hη.trans_le hηη) hη)]
    field_simp [hη.ne']
  simpa only [he] using hh

end EllipticLaw.Section4
