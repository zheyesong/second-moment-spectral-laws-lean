module

public import EllipticLaw.Section4.FockBrownRandomComparison
public import EllipticLaw.Section4.RandomMeasureAlmostSure
public import EllipticLaw.Section4.ZeroProbabilityMeasureCoe

/-! # Joint continuity and integrability of distances between phase-polynomial zero laws -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem abs_pair_boundedLipschitzDist_sub_le
    (μ ν κ ρ : ProbabilityMeasure ℂ) :
    |boundedLipschitzDist (μ : Measure ℂ) (ν : Measure ℂ) -
      boundedLipschitzDist (κ : Measure ℂ) (ρ : Measure ℂ)| ≤
      boundedLipschitzDist (μ : Measure ℂ) (κ : Measure ℂ) +
        boundedLipschitzDist (ν : Measure ℂ) (ρ : Measure ℂ) := by
  have h₁ := abs_boundedLipschitzDist_sub_le (μ : Measure ℂ) (κ : Measure ℂ) (ν : Measure ℂ)
  have h₂ := abs_boundedLipschitzDist_sub_le (ν : Measure ℂ) (ρ : Measure ℂ) (κ : Measure ℂ)
  rw [boundedLipschitzDist_comm (ν : Measure ℂ) (κ : Measure ℂ),
    boundedLipschitzDist_comm (ρ : Measure ℂ) (κ : Measure ℂ)] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem continuous_pair_boundedLipschitzDist :
    Continuous (fun p : ProbabilityMeasure ℂ × ProbabilityMeasure ℂ =>
      boundedLipschitzDist (p.1 : Measure ℂ) (p.2 : Measure ℂ)) := by
  apply continuous_iff_seqContinuous.mpr
  intro p p₀ hp
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  apply squeeze_zero (fun _ => abs_nonneg _)
    (fun n => abs_pair_boundedLipschitzDist_sub_le (p n).1 (p n).2 p₀.1 p₀.2)
  simpa only [add_zero] using!
    (boundedLipschitzDist_tendsto_zero_of_weak ((continuous_fst.tendsto p₀).comp hp)).add
      (boundedLipschitzDist_tendsto_zero_of_weak ((continuous_snd.tendsto p₀).comp hp))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem continuous_zeroMeasure_pair_distance (w v : PermutationPhases ι) :
    Continuous (fun p : (ι → ℂ) × Matrix ι ι ℂ =>
      boundedLipschitzDist (zeroMeasure w p.1 p.2) (zeroMeasure v p.1 p.2)) := by
  exact continuous_pair_boundedLipschitzDist.comp
    ((zeroProbabilityMeasure_continuous w).prodMk (zeroProbabilityMeasure_continuous v))

theorem random_zeroMeasure_pair_distance_integrable {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) [IsFiniteMeasure m] (w v : PermutationPhases ι)
    (a : ι → ℂ) {X : Ω → Matrix ι ι ℂ} (hX : Measurable X) :
    Integrable (fun ω => boundedLipschitzDist (zeroMeasure w a (X ω))
      (zeroMeasure v a (X ω))) m := by
  have hp : Measurable (fun ω => (a, X ω)) := measurable_const.prodMk hX
  have hm : Measurable (fun ω => boundedLipschitzDist (zeroMeasure w a (X ω))
      (zeroMeasure v a (X ω))) := by
    change Measurable ((fun p : (ι → ℂ) × Matrix ι ι ℂ =>
      boundedLipschitzDist (zeroMeasure w p.1 p.2) (zeroMeasure v p.1 p.2)) ∘
        (fun ω => (a, X ω)))
    exact (continuous_zeroMeasure_pair_distance w v).measurable.comp hp
  apply (integrable_const (2 : ℝ)).mono_nonneg hm.aestronglyMeasurable
  · exact ae_of_all m (fun ω => boundedLipschitzDist_nonneg
      (zeroMeasure w a (X ω)) (zeroMeasure v a (X ω)))
  · exact ae_of_all m (fun ω => boundedLipschitzDist_le_two
      (zeroMeasure w a (X ω)) (zeroMeasure v a (X ω)))

end EllipticLaw.Section5
