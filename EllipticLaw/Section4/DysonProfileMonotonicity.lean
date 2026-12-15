module

public import EllipticLaw.Section4.IntervalDerivativeBounds

/-! # Monotonicity of the finite Dyson potential in every variance -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quadraticProfilePath (S T : Profile ι) (t : ℝ) : Profile ι :=
  fun i j => S i j + t ^ 2 * (T i j - S i j)

theorem finiteDysonPotential_profile_mono (S T : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hST : ∀ i j, S i j ≤ T i j)
    (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    finiteDysonPotential S q hS hq hη ≤
      finiteDysonPotential T q (fun i j => (hS i j).trans (hST i j)) hq hη := by
  let P := quadraticProfilePath S T
  have hP (t : ℝ) (i j : ι) : 0 ≤ P t i j :=
    add_nonneg (hS i j) (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (hST i j)))
  let D := fun t => canonicalPositiveDysonSolution (P t) q (hP t) hq hη
  let F := fun t => finiteDysonPotential (P t) q (hP t) hq hη
  let f := fun t => ∑ i, ∑ j, (D t).u i * (D t).v j * (2 * t * (T i j - S i j))
  have hPc (t : ℝ) : ContDiffAt ℝ 1 P t := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    unfold P quadraticProfilePath
    fun_prop
  have hPd (t : ℝ) (i j : ι) : HasDerivAt (fun s => P s i j) (2 * t * (T i j - S i j)) t := by
    have hh := (hasDerivAt_const t (S i j)).add (((hasDerivAt_id t).pow 2).mul_const (T i j - S i j))
    change HasDerivAt (fun s => S i j + s ^ 2 * (T i j - S i j))
      (0 + ((2 : ℝ) * t ^ (2 - 1) * 1) * (T i j - S i j)) t at hh
    norm_num only [Nat.reduceSub, pow_one, mul_one, zero_add] at hh
    exact hh
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have hh := finiteDysonPotential_hasDerivAt_path P (fun _ => q) (fun _ => η)
      hP (fun _ => hq) (fun _ => hη) (hPc t) contDiffAt_const contDiffAt_const
      (fun i j => 2 * t * (T i j - S i j)) (fun _ => 0) 0
      (hPd t) (fun i => hasDerivAt_const t (q i)) (hasDerivAt_const t η)
    simpa only [zero_div, Finset.sum_const_zero, zero_add, zero_mul, add_zero] using hh
  have hh := unit_interval_increment_nonneg F f (fun t _ => hF t) (fun t ht => by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg ((D t).u_pos i).le ((D t).v_pos j).le)
      (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr (hST i j))))
  have hP0 : P 0 = S := by ext i j; simp only [P, quadraticProfilePath, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, add_zero]
  have hP1 : P 1 = T := by ext i j; simp only [P, quadraticProfilePath, one_pow, one_mul]; ring
  change 0 ≤ finiteDysonPotential (P 1) q (hP 1) hq hη - finiteDysonPotential (P 0) q (hP 0) hq hη at hh
  simp only [hP0, hP1] at hh
  linarith

end EllipticLaw.Section4
