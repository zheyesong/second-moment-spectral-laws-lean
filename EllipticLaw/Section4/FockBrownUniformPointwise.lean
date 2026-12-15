module
public import EllipticLaw.Section4.FockBrownPointwisePotential
public import EllipticLaw.Section4.ActivityFloorComparison

/-! # Uniform pointwise permanent comparison for Brown potentials with activities bounded below -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem uniform_permanent_fockBrown_pointwise_excess (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ ε : ℝ} (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : Fin (n + 1) → ℂ) (z : ℂ),
      (∀ i, q₀ ≤ diagonalActivity a z i) →
      0 ≤ permanentPressure (S.S n) a z - measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) a) z ∧
      permanentPressure (S.S n) a z - measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) a) z ≤ ε := by
  filter_upwards [uniform_log_permanent_zeroHeight_upper S hS hlog hq₀ hε] with n hn
  intro a z hz
  have hpos (i : Fin (n + 1)) : 0 < diagonalActivity a z i := hq₀.trans_le (hz i)
  have hLower := (fockBrownMeasure_dyson_permanent_bounds (S.S n) (fun _ _ => 0) (S.nonneg n)
    a z hpos (AdmissibleEdgeProfile.zero (S.S n))).2
  refine ⟨sub_nonneg.mpr hLower, ?_⟩
  rw [fockBrownMeasure_potential_eq_dyson (S.S n) (S.nonneg n) a z hpos]
  have h := hn (diagonalActivity a z) hz
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at *
  simp only [permanentPressure, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  change Real.log (Matrix.permanent (activityMatrix (S.S n) (diagonalActivity a z))) / (2 * (n + 1 : ℝ)) -
    zeroHeightDysonPotential (S.S n) (diagonalActivity a z) (S.nonneg n) hpos / (2 * (n + 1 : ℝ)) ≤ ε
  rw [← sub_div]
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hh := (div_le_iff₀ hN).mp h
  apply (div_le_iff₀ (by positivity : 0 < 2 * (n + 1 : ℝ))).mpr
  nlinarith

end EllipticLaw.Section4
