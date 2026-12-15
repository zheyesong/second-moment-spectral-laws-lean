module

public import EllipticLaw.Section5.RadialKernelActivity

/-! # Exact zero-height Dyson potential for every nonnegative diagonal variance profile -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_profile_nonneg (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∀ i j, 0 ≤ (Matrix.diagonal d : Profile ι) i j := by
  intro i j
  by_cases hij : i = j
  · subst j; simpa only [Matrix.diagonal_apply_eq] using hd i
  · simp only [Matrix.diagonal_apply_ne _ hij, le_refl]

theorem radialVariationalActivity_diagonal (d : ι → ℝ) (η : ℝ) (θ : ι → ℝ) (i : ι) :
    radialVariationalActivity (Matrix.diagonal d) η θ i = d i + η * Real.exp (-θ i) := by
  rw [radialVariationalActivity_expanded]
  simp [Matrix.diagonal_apply]

theorem finiteDysonPotential_diagonal_lower (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q) :
    (∑ i, radialVariationalKernel (d i) q) ≤ finiteDysonPotential (Matrix.diagonal d)
      (fun _ => q) (diagonal_profile_nonneg d hd) (fun _ => hq.le) hη := by
  let D := canonicalPositiveDysonSolution (Matrix.diagonal d) (fun _ => q)
    (diagonal_profile_nonneg d hd) (fun _ => hq.le) hη
  rw [show finiteDysonPotential (Matrix.diagonal d) (fun _ => q) (diagonal_profile_nonneg d hd)
      (fun _ => hq.le) hη = radialVariationalObjective (Matrix.diagonal d) η q (fun i => Real.log (D.v i)) from
    (radialVariationalObjective_at_dyson D (diagonal_profile_nonneg d hd) hη hq).symm]
  apply Finset.sum_le_sum
  intro i _
  have hActivity : d i ≤ radialVariationalActivity (Matrix.diagonal d) η (fun i => Real.log (D.v i)) i := by
    rw [radialVariationalActivity_diagonal]
    exact le_add_of_nonneg_right (mul_nonneg hη.le (Real.exp_pos _).le)
  exact ((radialVariationalKernel_activity_monotone hq) (hd i)
    ((hd i).trans hActivity) hActivity).trans (le_add_of_nonneg_right (by positivity))

theorem zeroHeightDysonPotential_diagonal (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) {q : ℝ} (hq : 0 < q) :
    zeroHeightDysonPotential (Matrix.diagonal d) (fun _ => q) (diagonal_profile_nonneg d hd) (fun _ => hq) =
      ∑ i, radialVariationalKernel (d i) q := by
  let η : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hZero : Tendsto η atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLimit := finiteDysonPotential_tendsto_zeroHeight (Matrix.diagonal d) (fun _ => q)
    (diagonal_profile_nonneg d hd) (fun _ => hq) η hη hZero
  have hUpper (n : ℕ) : finiteDysonPotential (Matrix.diagonal d) (fun _ => q)
      (diagonal_profile_nonneg d hd) (fun _ => hq.le) (hη n) ≤
      ∑ i, (radialVariationalKernel (d i + η n) q + η n) := by
    let D := canonicalPositiveDysonSolution (Matrix.diagonal d) (fun _ => q)
      (diagonal_profile_nonneg d hd) (fun _ => hq.le) (hη n)
    have h := radialVariationalObjective_dyson_minimizes D (diagonal_profile_nonneg d hd) (hη n) hq (fun _ => 0)
    rw [radialVariationalObjective_at_dyson D (diagonal_profile_nonneg d hd) (hη n) hq] at h
    change D.finitePotential ≤ _
    simpa only [radialVariationalObjective, radialVariationalActivity_diagonal,
      neg_zero, Real.exp_zero, mul_one] using h
  have hUlim : Tendsto (fun n => ∑ i, (radialVariationalKernel (d i + η n) q + η n))
      atTop (nhds (∑ i, radialVariationalKernel (d i) q)) := by
    apply tendsto_finsetSum
    intro i _
    have h := ((radialVariationalKernel_activity_continuousAt (hd i) hq).tendsto.comp
      (by simpa only [add_zero] using (hZero.const_add (d i)))).add hZero
    simpa only [add_zero, Function.comp_def] using h
  apply le_antisymm
  · exact le_of_tendsto_of_tendsto' hLimit hUlim hUpper
  · exact ge_of_tendsto hLimit (Eventually.of_forall (fun n =>
      finiteDysonPotential_diagonal_lower d hd (hη n) hq))

end EllipticLaw.Section5
