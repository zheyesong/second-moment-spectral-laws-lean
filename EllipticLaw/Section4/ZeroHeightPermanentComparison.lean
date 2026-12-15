module

public import EllipticLaw.Section4.SupportedBethePermanent
public import EllipticLaw.Section4.EdgeFunctionalBetheComparison
public import EllipticLaw.Section4.ZeroHeightPermanentUpper

/-! # The unconditional permanent comparison for the constructed finite Dyson limit

These are the deterministic inequalities in Lemma 4.4 and Proposition 4.6 for the
finite zero-height Dyson potential. Identifying it with the operator Brown potential
is a separate remaining theorem.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zeroHeightDysonPotential_le_log_permanent (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    zeroHeightDysonPotential S q hS hq ≤ Real.log (Matrix.permanent (activityMatrix S q)) := by
  apply zeroHeightDysonPotential_le_log_permanent_of_supported_bethe S q hS hq
  intro P hP hRow hCol hSupport
  apply supported_bethe_permanent_lower _ P _ hP hRow hCol hSupport
  intro i j
  unfold activityMatrix
  simp only [Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs <;> first | exact add_nonneg (hS i j) (hq i).le | simpa using hS i j

theorem zeroHeight_permanent_gap_nonneg (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    0 ≤ Real.log (Matrix.permanent (activityMatrix S q)) - zeroHeightDysonPotential S q hS hq :=
  sub_nonneg.mpr (zeroHeightDysonPotential_le_log_permanent S q hS hq)

/-- Uniform normalized comparison for activities bounded below. -/
theorem uniform_log_permanent_zeroHeight_comparison (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ ε : ℝ} (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i),
      0 ≤ (Real.log (Matrix.permanent (activityMatrix (S.S n) q)) -
        zeroHeightDysonPotential (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))) / (n + 1 : ℝ) ∧
      (Real.log (Matrix.permanent (activityMatrix (S.S n) q)) -
        zeroHeightDysonPotential (S.S n) q (S.nonneg n) (fun i => hq₀.trans_le (hq i))) / (n + 1 : ℝ) ≤ ε := by
  filter_upwards [uniform_log_permanent_zeroHeight_upper S hS hlog hq₀ hε] with n hn
  intro q hq
  exact ⟨div_nonneg (zeroHeight_permanent_gap_nonneg _ _ _ _) (by positivity), hn q hq⟩

theorem zeroHeight_permanent_gap_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (q : (n : ℕ) → Fin (n + 1) → ℝ) (hq : ∀ n i, q₀ ≤ q n i) :
    Tendsto (fun n => (Real.log (Matrix.permanent (activityMatrix (S.S n) (q n))) -
      zeroHeightDysonPotential (S.S n) (q n) (S.nonneg n) (fun i => hq₀.trans_le (hq n i))) /
        (n + 1 : ℝ)) atTop (nhds 0) := by
  simpa only [max_eq_right (zeroHeight_permanent_gap_nonneg _ _ _ _)] using
    zeroHeight_permanent_positive_excess_tendsto S hS hlog hq₀ q hq

end EllipticLaw.Section4
