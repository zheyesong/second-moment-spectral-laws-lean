module

public import EllipticLaw.Section4.MeanZeroPotentialTriangle
public import EllipticLaw.Section4.Proposition43

/-! # Zero-measure comparison from a deterministic pressure/potential comparison

These transfer theorems apply to actual polynomial zeros and any moving,
uniformly tight compactly supported comparison measures. Applying them to Brown
measures still requires proving the separate Brown-potential comparison.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def pressurePotentialDistance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Profile ι) (a : ι → ℂ) (ν : Measure ℂ) (T : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) T, |permanentPressure S a z - measureLogPotential ν z|

theorem mean_zeroMeasure_comparison_of_pressure (L : EntryLaw) (S : GeneralProfileSequence)
    (D : PressureRescaling S)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ C) (hTight : UniformCutoffTight ν)
    (hPressure : ∀ T : ℝ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) T)
      atTop (nhds 0)) :
    Tendsto (fun n => ∫ ω, boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n) ∂m)
      atTop (nhds 0) := by
  have hExpected (T η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      Integrable (phaseLogPressureError (w n) (S.S n) (a n))
        ((sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))).prod
          ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T))) ∧
      localLogPressureError L.toCenteredUnitLaw (w n) (S.S n) (a n) (Metric.closedBall (0 : ℂ) T) < η := by
    letI : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) T)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) T).measure_lt_top.ne
    filter_upwards [dini_uniform_local_pressure_small L S D.row D.col D.row_nonneg D.col_nonneg
      D.bound_pos D.row_bound D.col_bound D.diffuse D.cost_bounded (Metric.closedBall (0 : ℂ) T) η hη] with n hn
    exact ⟨(hn (w n) (a n)).1, (hn (w n) (a n)).2.2⟩
  apply mean_boundedLipschitzDist_tendsto_zero_of_local_potential_distance m
    (fun n ω => zeroMeasure (w n) (a n) (X n ω)) ν
    (fun n ω => ⟨phaseRootRadius (w n) (a n) (X n ω), zeroMeasure_ae_root_norm_bound _ _ _⟩) hν
  · intro n
    exact random_boundedLipschitzDist_zeroMeasure_integrable m (w n)
      (a := fun _ => a n) measurable_const (hX n) ((ν n).toProbabilityMeasure)
  · intro T
    filter_upwards [hExpected T 1 zero_lt_one] with n hn
    obtain ⟨C, hC⟩ := hν n
    exact (mean_localPotentialDistance_zeroMeasure_bound L (w n) (S.S n) (a n) (S.nonneg n)
      m (X n) (hX n) (hlaw n) (ν n) hC T hn.1).1
  · intro T
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      exact Eventually.of_forall (fun n => hb.trans_le
        (integral_nonneg (fun ω => localPotentialDistance_nonneg _ _ _)))
    · intro η hη
      filter_upwards [hExpected T (η / 2) (by linarith),
        (hPressure T).eventually (eventually_lt_nhds (show 0 < η / 2 by linarith))] with n hn hpn
      obtain ⟨C, hC⟩ := hν n
      have hh := (mean_localPotentialDistance_zeroMeasure_bound L (w n) (S.S n) (a n) (S.nonneg n)
        m (X n) (hX n) (hlaw n) (ν n) hC T hn.1).2
      calc
        _ ≤ localLogPressureError L.toCenteredUnitLaw (w n) (S.S n) (a n)
            (Metric.closedBall (0 : ℂ) T) + pressurePotentialDistance (S.S n) (a n) (ν n) T := hh
        _ < η / 2 + η / 2 := add_lt_add hn.2 hpn
        _ = η := by ring
  · exact hTight

theorem ae_zeroMeasure_comparison_of_pressure (L : EntryLaw) (S : GeneralProfileSequence)
    (D : PressureRescaling S) {B β : ℝ} (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) m =
      Measure.map (randomMatrix (S.S n)) (sampleMeasure L.toCenteredUnitLaw (Fin (n + 1))))
    (ν : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (ν n)]
    (hν : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂ν n, ‖z‖ ≤ C) (hTight : UniformCutoffTight ν)
    (hPressure : ∀ k : ℕ, Tendsto (fun n => pressurePotentialDistance (S.S n) (a n) (ν n) (k : ℝ))
      atTop (nhds 0)) :
    ∀ᵐ ω ∂m, Tendsto (fun n => boundedLipschitzDist (zeroMeasure (w n) (a n) (X n ω)) (ν n))
      atTop (nhds 0) := by
  apply ae_boundedLipschitzDist_tendsto_zero_of_local_potential_distance m
    (fun n ω => zeroMeasure (w n) (a n) (X n ω)) ν
    (fun n ω => ⟨phaseRootRadius (w n) (a n) (X n ω), zeroMeasure_ae_root_norm_bound _ _ _⟩) hν _ hTight
  filter_upwards [proposition43_almostSure_integer_disks L S D hB hβ hEntry w a m X hX hlaw] with ω hω
  intro k
  have hSum : Tendsto (fun n =>
      (∫ z in Metric.closedBall (0 : ℂ) (k : ℝ),
        matrixPhasePressureError (w n) (S.S n) (a n) (X n) (ω, z)) +
      pressurePotentialDistance (S.S n) (a n) (ν n) (k : ℝ)) atTop (nhds 0) := by
    simpa only [add_zero] using! (hω k).add (hPressure k)
  apply squeeze_zero (fun n => localPotentialDistance_nonneg _ _ _) _ hSum
  intro n
  obtain ⟨C, hC⟩ := hν n
  exact (zero_pressure_potential_triangle (w n) (S.S n) (a n) (X n ω) (S.nonneg n) (ν n) hC (k : ℝ)).2.2

end EllipticLaw.Section4
