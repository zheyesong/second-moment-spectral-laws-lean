module

public import EllipticLaw.Section5.RadialObjectiveStationarity
public import EllipticLaw.Section4.FockZeroHeightPotential

/-! # Lemma 5.4: the attained radial variational formula -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem radialVariationalObjective_dyson_minimizes {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (hS : ∀ i j, 0 ≤ S i j)
    (hη : 0 < η) (hq : 0 < q) (θ : ι → ℝ) :
    radialVariationalObjective S η q (fun j => Real.log (D.v j)) ≤
      radialVariationalObjective S η q θ := by
  let h := fun j => θ j - Real.log (D.v j)
  let F := fun t : ℝ => radialVariationalObjective S η q (fun j => Real.log (D.v j) + t * h j)
  have hC : ConvexOn ℝ Set.univ F := radialVariationalObjective_path_convex S hS hη hq _ h
  have hD : HasDerivAt F 0 0 := radialVariationalObjective_stationary D hS hη hq h
  have hMin := hC.isMinOn_of_rightDeriv_eq_zero (by simp : (0 : ℝ) ∈ interior (Set.univ : Set ℝ))
    (hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have hh : F 0 ≤ F 1 := hMin (Set.mem_univ (1 : ℝ))
  have he : (fun j => Real.log (D.v j) + 1 * h j) = θ := by funext j; dsimp [h]; ring
  change radialVariationalObjective S η q (fun j => Real.log (D.v j) + 0 * h j) ≤
    radialVariationalObjective S η q (fun j => Real.log (D.v j) + 1 * h j) at hh
  simpa only [he, zero_mul, add_zero] using hh

theorem lemma54_finite_dyson_variational_formula (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {η q : ℝ} (hη : 0 < η) (hq : 0 < q) :
    finiteDysonPotential S (fun _ => q) hS (fun _ => hq.le) hη =
      ⨅ θ : ι → ℝ, radialVariationalObjective S η q θ := by
  apply le_antisymm
  · apply le_ciInf
    intro θ
    let D := canonicalPositiveDysonSolution S (fun _ => q) hS (fun _ => hq.le) hη
    rw [show finiteDysonPotential S (fun _ => q) hS (fun _ => hq.le) hη =
      radialVariationalObjective S η q (fun j => Real.log (D.v j)) from
        (radialVariationalObjective_at_dyson D hS hη hq).symm]
    exact radialVariationalObjective_dyson_minimizes D hS hη hq θ
  · exact radialVariationalObjective_inf_le_finitePotential S hS hη hq

theorem lemma54_infimum_attained (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {η q : ℝ} (hη : 0 < η) (hq : 0 < q) :
    let D := canonicalPositiveDysonSolution S (fun _ => q) hS (fun _ => hq.le) hη
    radialVariationalObjective S η q (fun j => Real.log (D.v j)) =
      ⨅ θ : ι → ℝ, radialVariationalObjective S η q θ := by
  dsimp only
  rw [radialVariationalObjective_at_dyson _ hS hη hq,
    ← lemma54_finite_dyson_variational_formula S hS hη hq]
  rfl

theorem radialVariationalActivity_expanded (S : Profile ι) (η : ℝ) (θ : ι → ℝ) (i : ι) :
    radialVariationalActivity S η θ i =
      (∑ j, S i j * Real.exp (θ j - θ i)) + η * Real.exp (-θ i) := by
  unfold radialVariationalActivity
  rw [add_div, Finset.sum_div, Real.exp_neg]
  simp_rw [Real.exp_sub]
  have he : (∑ j, S i j * Real.exp (θ j) / Real.exp (θ i)) =
      ∑ j, S i j * (Real.exp (θ j) / Real.exp (θ i)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  ring

variable [Nonempty ι]

theorem lemma54_regularized_brown_variational_formula (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) (hz : z ≠ 0) {η : ℝ} (hη : 0 < η) :
    (2 * Fintype.card ι : ℝ) * fockRegularizedLogPotential S (fun _ => 0) η z =
      ⨅ θ : ι → ℝ, radialVariationalObjective S η (‖z‖ ^ 2) θ := by
  have hq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [fockRegularizedLogPotential_eq_activityDyson S hS (fun _ => 0) z hη]
  have he : diagonalActivity (fun _ : ι => 0) z = fun _ => ‖z‖ ^ 2 := by
    funext i
    simp only [diagonalActivity, sub_zero]
  simp only [he]
  rw [mul_div_cancel₀ _ (by positivity : (2 * Fintype.card ι : ℝ) ≠ 0)]
  exact lemma54_finite_dyson_variational_formula S hS hη hq

end EllipticLaw.Section5
