module

public import EllipticLaw.Section4.FockBrownMeasureExistence
public import EllipticLaw.Section4.PressureLimitLaplacian

/-! # Unconditional permanent comparison and weak-limit criterion for the constructed Brown laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff Distributions
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockBrownMeasure_cfc_limit_ae (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    ∀ᵐ z ∂(volume : Measure ℂ), Tendsto (fun n => fockRegularizedLogPotential S a (η n) z)
      atTop (nhds (measureLogPotential (fockBrownMeasure S hS a) z)) := by
  filter_upwards [ae_diagonalActivity_pos a, fockBrownMeasure_potential_ae S hS a] with z hz hpot
  have hne (i : ι) : a i ≠ z := by
    intro hi
    have h := hz i
    simp only [diagonalActivity, hi, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
    linarith
  rw [← hpot]
  exact fockRegularizedLogPotential_tendsto_zeroHeight S hS a z hne η hη hlim

theorem fockBrownMeasure_distributional_laplacian (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    planarDistributionLaplacian (planeFunctionDistribution (fockZeroHeightLogPotentialRepresentative S a)) =
      (2 * Real.pi) • planeMeasureDistribution (fockBrownMeasure S hS a : Measure ℂ) :=
  (fockBrownMeasure_characterization S hS a).distributional_laplacian

theorem fockBrownMeasure_profileBlowup {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    fockBrownMeasure (profileBlowup S β) (profileBlowup_nonneg hS) (fun p => a p.1) =
      fockBrownMeasure S hS a := by
  exact (fockBrownMeasure_unique _ _ _
    ((fockBrownMeasure_characterization S hS a).profileBlowup hS)).symm

theorem fockBrownMeasure_potential_le_permanent_ae (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), measureLogPotential (fockBrownMeasure S hS a) z ≤ permanentPressure S a z := by
  filter_upwards [fockBrownMeasure_potential_ae S hS a,
    fockZeroHeightLogPotentialRepresentative_le_permanent_ae S hS a] with z hz hle
  rwa [hz] at hle

theorem uniform_permanentPressure_fockBrown_small (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin (n + 1) → ℂ,
      pressurePotentialDistance (S.S n) a (fockBrownMeasure (S.S n) (S.nonneg n) a) T ≤ ε := by
  filter_upwards [uniform_planarLocalDistance_permanent_fock_small S hDiff hlog T hε] with n hn
  intro a
  rw [(fockBrownMeasure_characterization (S.S n) (S.nonneg n) a).pressurePotentialDistance_eq]
  exact hn a

theorem permanentPressure_fockBrown_tendsto (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (T : ℝ) :
    Tendsto (fun n => pressurePotentialDistance (S.S n) (a n)
      (fockBrownMeasure (S.S n) (S.nonneg n) (a n)) T) atTop (nhds 0) :=
  pressurePotentialDistance_fockBrown_tendsto S hDiff hlog a
    (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n))
    (fun n => fockBrownMeasure_characterization (S.S n) (S.nonneg n) (a n)) T

theorem fockBrownMeasures_uniform_log_tails (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n)))) :
    UniformLogarithmicTails (fun n => (fockBrownMeasure (S.S n) (S.nonneg n) (a n) : Measure ℂ)) :=
  uniformLogarithmicTails_of_row_tails_pressure S hRows a hA _
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n))
    (permanentPressure_fockBrown_tendsto S hDiff (row_tails_imply_bounded_log_row_average S hRows) a)

theorem fockBrown_weak_limit_iff_permanent_pressure_limit (S : GeneralProfileSequence)
    (hDiff : VanishingMaxEntry S) (hRows : HasLogarithmicRowTails S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hA : BddAbove (Set.range (fun n => diagonalMeanSquare (a n)))) :
    (∃ ν : ProbabilityMeasure ℂ, Tendsto (fun n => fockBrownMeasure (S.S n) (S.nonneg n) (a n)) atTop (nhds ν)) ↔
    ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1 (fun n => permanentPressure (S.S n) (a n)) g :=
  exists_weak_limit_iff_exists_permanent_pressure_limit S hRows a hA _
    (fun n => fockBrownMeasure_logMoment (S.S n) (S.nonneg n) (a n))
    (permanentPressure_fockBrown_tendsto S hDiff (row_tails_imply_bounded_log_row_average S hRows) a)

end EllipticLaw.Section4
