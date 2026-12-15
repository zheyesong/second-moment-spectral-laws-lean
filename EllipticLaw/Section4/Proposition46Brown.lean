module
public import EllipticLaw.Section4.FockBrownUniformPointwise

/-! # Proposition 4.6 in the paper's normalization -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

theorem proposition46_brown_normalized_excess (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ ε : ℝ} (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : Fin (n + 1) → ℂ) (z : ℂ), (∀ i, q₀ ≤ diagonalActivity a z i) →
      0 ≤ (Real.log (Matrix.permanent (activityMatrix (S.S n) (diagonalActivity a z))) -
        2 * (n + 1 : ℝ) * measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) a) z) / (n + 1 : ℝ) ∧
      (Real.log (Matrix.permanent (activityMatrix (S.S n) (diagonalActivity a z))) -
        2 * (n + 1 : ℝ) * measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) a) z) / (n + 1 : ℝ) ≤ ε := by
  filter_upwards [uniform_permanent_fockBrown_pointwise_excess S hS hlog hq₀ (half_pos hε)] with n hn
  intro a z hz
  have h := hn a z hz
  have he : (Real.log (Matrix.permanent (activityMatrix (S.S n) (diagonalActivity a z))) -
      2 * (n + 1 : ℝ) * measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) a) z) / (n + 1 : ℝ) =
      2 * (permanentPressure (S.S n) a z - measureLogPotential (fockBrownMeasure (S.S n) (S.nonneg n) a) z) := by
    simp only [permanentPressure, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  rw [he]
  constructor <;> linarith [h.1, h.2]

end EllipticLaw.Section4
