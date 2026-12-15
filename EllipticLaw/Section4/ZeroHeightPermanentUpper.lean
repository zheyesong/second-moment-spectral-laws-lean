module

public import EllipticLaw.Section4.ZeroHeightDysonPotential

/-! # The diffuse permanent upper comparison at the constructed zero-height limit -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem uniform_log_permanent_zeroHeight_upper (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ ε : ℝ} (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i),
      (Real.log (Matrix.permanent (activityMatrix (S.S n) q)) -
        zeroHeightDysonPotential (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))) / (n + 1 : ℝ) ≤ ε := by
  filter_upwards [uniform_log_permanent_finiteDyson_upper S hS hlog hq₀ hε] with n hn
  intro q hq
  have hl := (tendsto_const_nhds (x := Real.log (Matrix.permanent (activityMatrix (S.S n) q)))).sub
    (logHeightDysonPotential_tendsto (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i)))
  have hlim := hl.div_const (n + 1 : ℝ)
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun t => hn q hq (Real.exp (-t)) (Real.exp_pos (-t)))

theorem zeroHeight_permanent_positive_excess_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (q : (n : ℕ) → Fin (n + 1) → ℝ) (hq : ∀ n i, q₀ ≤ q n i) :
    Tendsto (fun n => max 0 (Real.log (Matrix.permanent (activityMatrix (S.S n) (q n))) -
      zeroHeightDysonPotential (S.S n) (q n) (S.nonneg n) (fun i => hq₀.trans_le (hq n i))) /
        (n + 1 : ℝ)) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (div_nonneg (le_max_left _ _) (by positivity)))
  · intro b hb
    filter_upwards [uniform_log_permanent_zeroHeight_upper S hS hlog hq₀ (show 0 < b / 2 by linarith)] with n hn
    have hh := (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mp (hn (q n) (hq n))
    apply (div_lt_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).mpr
    apply max_lt
    · positivity
    · nlinarith [show (0 : ℝ) < n + 1 by positivity]

end EllipticLaw.Section4
