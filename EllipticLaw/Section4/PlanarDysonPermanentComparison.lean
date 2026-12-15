module

public import EllipticLaw.Section4.ZeroHeightPermanentComparison
public import EllipticLaw.Section4.UniformPlanarDysonUpper
public import EllipticLaw.Section4.PlanarLocalL1

/-! # The full local L1 comparison with the constructed finite Dyson potential -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dysonProfilePotential_le_permanentPressure_ae (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    ∀ᵐ z ∂(volume : Measure ℂ), dysonProfilePotential S a hS z ≤ permanentPressure S a z := by
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  rw [dysonProfilePotential_off_centers S a hS z hz]
  unfold permanentPressure
  exact div_le_div_of_nonneg_right (zeroHeightDysonPotential_le_log_permanent S _ hS hz) (by positivity)

theorem absolute_dysonPressureError_eq_positive_ae (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) :
    (fun z => |permanentPressure S a z - dysonProfilePotential S a hS z|) =ᵐ[(volume : Measure ℂ)]
      positiveDysonPressureExcess S a hS := by
  filter_upwards [dysonProfilePotential_le_permanentPressure_ae S a hS] with z hz
  have h := sub_nonneg.mpr hz
  simp only [positiveDysonPressureExcess, abs_of_nonneg h, max_eq_right h]

/-- On every disk the one-sided error previously proved is now the full L1 error. -/
theorem integral_absolute_dysonPressureError_eq [Nonempty ι] (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) (R : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) R, |permanentPressure S a z - dysonProfilePotential S a hS z|) =
      localPositiveDysonError S a hS R :=
  integral_congr_ae (ae_restrict_of_ae (absolute_dysonPressureError_eq_positive_ae S a hS))

theorem planarLocalDistance_dyson_le_positive [Nonempty ι] (S : Profile ι) (a : ι → ℂ)
    (hS : ∀ i j, 0 ≤ S i j) {T R : ℝ} (hTR : T < R) :
    planarLocalDistance (permanentPressure S a) (dysonProfilePotential S a hS) T ≤
      localPositiveDysonError S a hS R := by
  unfold planarLocalDistance localPositiveDysonError
  rw [integral_congr_ae (ae_restrict_of_ae (absolute_dysonPressureError_eq_positive_ae S a hS))]
  apply setIntegral_mono_set (positiveDysonPressureExcess_integrableOn_ball S a hS R)
    (Eventually.of_forall (fun z => positiveDysonPressureExcess_nonneg S a hS z))
  exact Eventually.of_forall (fun _ hz => Metric.closedBall_subset_ball hTR hz)

/-- The deterministic local L1 comparison is uniform over every diagonal field.
No norm bound on that field is needed for this part. -/
theorem uniform_planarLocalDistance_permanent_dyson_small (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin (n + 1) → ℂ,
      planarLocalDistance (permanentPressure (S.S n) a) (dysonProfilePotential (S.S n) a (S.nonneg n)) T ≤ ε := by
  let R := max T 0 + 1
  have hR : 0 ≤ R := by dsimp [R]; have := le_max_right T 0; linarith
  have hTR : T < R := by dsimp [R]; have := le_max_left T 0; linarith
  filter_upwards [uniform_localPositiveDysonError_small S hS hlog hR hε] with n hn
  intro a
  exact (planarLocalDistance_dyson_le_positive (S.S n) a (S.nonneg n) hTR).trans (hn a)

theorem planarLocalDistance_permanent_dyson_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (T : ℝ) :
    Tendsto (fun n => planarLocalDistance (permanentPressure (S.S n) (a n))
      (dysonProfilePotential (S.S n) (a n) (S.nonneg n)) T) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (planarLocalDistance_nonneg _ _ _))
  · intro b hb
    filter_upwards [uniform_planarLocalDistance_permanent_dyson_small S hS hlog T (show 0 < b / 2 by linarith)] with n hn
    exact (hn (a n)).trans_lt (by linarith)

end EllipticLaw.Section4
