module

public import EllipticLaw.Section4.DysonExteriorNormalization

/-! # Convexity, Lipschitz bounds and exterior values of the finite radial Dyson pressure -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteRadialDysonPressure (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (t : ℝ) : ℝ :=
  logActivityDysonPotential S hS (fun _ => t) / Fintype.card ι

theorem finiteRadialDysonPressure_convex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ConvexOn ℝ Set.univ (finiteRadialDysonPressure S hS) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  have hh := (logActivityDysonPotential_convex S hS).2 (Set.mem_univ (fun _ : ι => u))
    (Set.mem_univ (fun _ : ι => v)) ha hb hab
  have he : a • (fun _ : ι => u) + b • (fun _ : ι => v) = (fun _ : ι => a * u + b * v) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [he] at hh
  change logActivityDysonPotential S hS (fun _ => a * u + b * v) / Fintype.card ι ≤
    a * (logActivityDysonPotential S hS (fun _ => u) / Fintype.card ι) +
      b * (logActivityDysonPotential S hS (fun _ => v) / Fintype.card ι)
  exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg (Fintype.card ι))).trans_eq (by ring)

variable [Nonempty ι]

theorem finiteRadialDysonPressure_increment_bounds (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ finiteRadialDysonPressure S hS b - finiteRadialDysonPressure S hS a ∧
      finiteRadialDysonPressure S hS b - finiteRadialDysonPressure S hS a ≤ b - a := by
  have hh := zeroHeightDysonPotential_activity_ratio_bounds S (fun _ => Real.exp a) (fun _ => Real.exp b)
    hS (fun _ => Real.exp_pos _) (fun _ => Real.exp_le_exp.mpr hab)
  simp only [Real.log_div (Real.exp_pos b).ne' (Real.exp_pos a).ne', Real.log_exp,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  unfold finiteRadialDysonPressure logActivityDysonPotential
  rw [← sub_div]
  exact ⟨div_nonneg hh.1 hn.le, (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using! hh.2)⟩

theorem finiteRadialDysonPressure_monotone (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    Monotone (finiteRadialDysonPressure S hS) := fun _ _ hab =>
  sub_nonneg.mp (finiteRadialDysonPressure_increment_bounds S hS hab).1

theorem finiteRadialDysonPressure_lipschitz (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    LipschitzWith 1 (finiteRadialDysonPressure S hS) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total a b with hab | hba
  · have hh := finiteRadialDysonPressure_increment_bounds S hS hab
    rw [abs_of_nonpos (by linarith : finiteRadialDysonPressure S hS a - finiteRadialDysonPressure S hS b ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have hh := finiteRadialDysonPressure_increment_bounds S hS hba
    rw [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hh.2

theorem finiteRadialDysonPressure_exterior (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (t : ℝ) (hRows : ∀ i, (∑ j, S i j) ≤ Real.exp t) : finiteRadialDysonPressure S hS t = t := by
  unfold finiteRadialDysonPressure logActivityDysonPotential
  rw [zeroHeightDysonPotential_radial_exterior S hS t hRows]
  exact mul_div_cancel_left₀ t (by exact_mod_cast Fintype.card_ne_zero)

end EllipticLaw.Section4
