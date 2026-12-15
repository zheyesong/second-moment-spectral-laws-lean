module

public import EllipticLaw.Section4.PhaseMarginalFourthMoment
public import EllipticLaw.Appendix.LocalFourthMoment
public import EllipticLaw.Appendix.FiniteFiberIntegral

/-! # Almost-sure local logarithmic concentration for arbitrary phases

Only the marginal entry laws are specified at each size. Independence between
different matrix sizes is not required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem normalizedPhaseLog_local_fourth_moment (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (w : PermutationPhases (Fin n)) (S : Profile (Fin n)) (a : Fin n → ℂ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → Matrix (Fin n) (Fin n) ℂ), Measurable X →
      Measure.map X μ = Measure.map (randomMatrix S) (sampleMeasure L (Fin n)) →
      ∀ (ν : Measure ℂ) [IsFiniteMeasure ν],
      let G := fun p : Ω × ℂ => normalizedPhaseLog w a (X p.1) p.2 -
        ∫ x, normalizedPhaseLog w a (randomMatrix S x) p.2 ∂sampleMeasure L (Fin n)
      Integrable (fun x => (∫ z, |G (x, z)| ∂ν) ^ 4) μ ∧
      (∫ x, (∫ z, |G (x, z)| ∂ν) ^ 4 ∂μ) ≤ ν.real Set.univ ^ 4 * C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := normalizedPhaseLog_fourth_moment L hB hβ hEntry
  refine ⟨C, hC, ?_⟩
  intro n hn w S a Ω _ μ _ X hX hlaw ν _ G
  have hm : Measurable G := (normalizedPhaseLog_random_joint_measurable w a hX).sub
    ((normalizedPhaseLog_canonical_mean_measurable L w S a).comp measurable_snd)
  have hp (z : ℂ) : Integrable (fun x => G (x, z) ^ 4) μ ∧
      (∫ x, G (x, z) ^ 4 ∂μ) ≤ C / (n : ℝ) ^ 2 :=
    hb hn w S a μ X hX hlaw z
  have hi : Integrable (fun p => G p ^ 4) (μ.prod ν) := by
    have hh := integrable_of_finite_uniform_nonnegative_fibers ν μ
      ((hm.comp measurable_swap).pow_const 4) (fun p => by positivity)
      (C / (n : ℝ) ^ 2) hp
    simpa only [Function.comp_def] using! hh.1.swap
  have hh := local_L1_fourth_moment_rate μ ν hm hi (ae_of_all ν (fun z => (hp z).2))
  simpa only [mul_div_assoc] using! hh

theorem ae_local_normalizedPhaseLog_concentration (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1)))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ = Measure.map (randomMatrix (S n)) (sampleMeasure L (Fin (n + 1))))
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∫ z,
      |normalizedPhaseLog (w n) (a n) (X n x) z -
        ∫ y, normalizedPhaseLog (w n) (a n) (randomMatrix (S n) y) z ∂sampleMeasure L (Fin (n + 1))| ∂ν)
      atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := normalizedPhaseLog_fourth_moment L hB hβ hEntry
  let G : ℕ → Ω × ℂ → ℝ := fun n p => normalizedPhaseLog (w n) (a n) (X n p.1) p.2 -
    ∫ y, normalizedPhaseLog (w n) (a n) (randomMatrix (S n) y) p.2 ∂sampleMeasure L (Fin (n + 1))
  have hm (n : ℕ) : Measurable (G n) :=
    (normalizedPhaseLog_random_joint_measurable (w n) (a n) (hX n)).sub
      ((normalizedPhaseLog_canonical_mean_measurable L (w n) (S n) (a n)).comp measurable_snd)
  have hp (n : ℕ) (z : ℂ) : Integrable (fun x => G n (x, z) ^ 4) μ ∧
      (∫ x, G n (x, z) ^ 4 ∂μ) ≤ C / (n + 1 : ℝ) ^ 2 := by
    simpa only [G, Nat.cast_add, Nat.cast_one] using!
      hb (n := n + 1) (by omega) (w n) (S n) (a n) μ (X n) (hX n) (hlaw n) z
  have hi (n : ℕ) : Integrable (fun p => G n p ^ 4) (μ.prod ν) := by
    have hh := integrable_of_finite_uniform_nonnegative_fibers ν μ
      (((hm n).comp measurable_swap).pow_const 4) (fun p => by positivity)
      (C / (n + 1 : ℝ) ^ 2) (hp n)
    simpa only [Function.comp_def] using! hh.1.swap
  exact ae_local_L1_zero_of_fourth_moment_rate μ ν G C hm hi
    (fun n => ae_of_all ν (fun z => (hp n z).2))

theorem ae_integer_disk_normalizedPhaseLog_concentration (L : CenteredUnitLaw) {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β)
    (hEntry : ∀ v : ℂ, HasPowerSmallBall L.law (fun z => z - v) B β)
    (w : (n : ℕ) → PermutationPhases (Fin (n + 1)))
    (S : (n : ℕ) → Profile (Fin (n + 1))) (a : (n : ℕ) → Fin (n + 1) → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, Measure.map (X n) μ = Measure.map (randomMatrix (S n)) (sampleMeasure L (Fin (n + 1)))) :
    ∀ᵐ x ∂μ, ∀ r : ℕ, Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) (r : ℝ),
      |normalizedPhaseLog (w n) (a n) (X n x) z -
        ∫ y, normalizedPhaseLog (w n) (a n) (randomMatrix (S n) y) z ∂sampleMeasure L (Fin (n + 1))|)
      atTop (nhds 0) := by
  apply ae_all_iff.mpr
  intro r
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) (r : ℝ))) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) (r : ℝ)).measure_lt_top.ne
  exact ae_local_normalizedPhaseLog_concentration L hB hβ hEntry w S a μ X hX hlaw _

end EllipticLaw.Section4
