module

public import EllipticLaw.Appendix.BoundedLipschitzSeparation
public import EllipticLaw.Appendix.EmpiricalSpectralContinuity

/-! # Bounded-Lipschitz convergence and empirical-spectrum measurability -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]

theorem boundedLipschitzDist_tendsto_zero_of_weak
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (nhds ν)) :
    Tendsto (fun n => boundedLipschitzDist (μ n : Measure E) (ν : Measure E)) atTop (nhds 0) := by
  have hLP := LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp hμ
  have hdist := hLP.dist (tendsto_const_nhds (x := LevyProkhorov.ofMeasure ν))
  simp only [dist_self,LevyProkhorov.dist_probabilityMeasure_def] at hdist
  change Tendsto (fun n => levyProkhorovDist (μ n : Measure E) (ν : Measure E))
    atTop (nhds 0) at hdist
  apply squeeze_zero (fun n => boundedLipschitzDist_nonneg (μ n : Measure E) (ν : Measure E))
    (fun n => boundedLipschitzDist_le_three_levyProkhorovDist (μ n : Measure E) (ν : Measure E))
  simpa only [mul_zero] using tendsto_const_nhds.mul hdist

theorem continuous_boundedLipschitzDist_right (ν : ProbabilityMeasure E) :
    Continuous (fun μ : ProbabilityMeasure E => boundedLipschitzDist (μ : Measure E) (ν : Measure E)) := by
  apply continuous_iff_seqContinuous.mpr
  intro μ κ hμ
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  apply squeeze_zero (fun n => abs_nonneg _)
    (fun n => abs_boundedLipschitzDist_sub_le (μ n : Measure E) (κ : Measure E) (ν : Measure E))
  exact boundedLipschitzDist_tendsto_zero_of_weak hμ

theorem weak_tendsto_of_boundedLipschitzDist_tendsto_zero
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto (fun n => boundedLipschitzDist (μ n : Measure E) (ν : Measure E))
      atTop (nhds 0)) : Tendsto μ atTop (nhds ν) := by
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hμ
  simp only [Real.sqrt_zero] at hroot
  change Tendsto (fun n => Real.sqrt (boundedLipschitzDist (μ n : Measure E) (ν : Measure E)))
    atTop (nhds 0) at hroot
  have hdist : Tendsto (fun n => levyProkhorovDist (μ n : Measure E) (ν : Measure E))
      atTop (nhds 0) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun n => levyProkhorovDist_le_sqrt_boundedLipschitzDist (μ n : Measure E) (ν : Measure E)) hroot
  have hlp : Tendsto (fun n => LevyProkhorov.ofMeasure (μ n)) atTop
      (nhds (LevyProkhorov.ofMeasure ν)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hdist
  simpa only [Function.comp_def] using!
    LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hlp

theorem weak_tendsto_iff_boundedLipschitzDist_tendsto_zero
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} :
    Tendsto μ atTop (nhds ν) ↔
      Tendsto (fun n => boundedLipschitzDist (μ n : Measure E) (ν : Measure E))
        atTop (nhds 0) :=
  ⟨boundedLipschitzDist_tendsto_zero_of_weak,weak_tendsto_of_boundedLipschitzDist_tendsto_zero⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def empiricalProbabilityMeasure (A : Matrix ι ι ℂ) : ProbabilityMeasure ℂ :=
  (empiricalEigenvalueMeasure A).toProbabilityMeasure

theorem empiricalProbabilityMeasure_coe (A : Matrix ι ι ℂ) :
    (empiricalProbabilityMeasure A : Measure ℂ)=empiricalEigenvalueMeasure A := rfl

theorem continuous_empiricalProbabilityMeasure :
    Continuous (empiricalProbabilityMeasure (ι := ι)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  exact continuous_integral_empiricalEigenvalueMeasure f

theorem continuous_boundedLipschitzDist_empirical (ν : ProbabilityMeasure ℂ) :
    Continuous (fun A : Matrix ι ι ℂ => boundedLipschitzDist (empiricalEigenvalueMeasure A) (ν : Measure ℂ)) :=
  (continuous_boundedLipschitzDist_right ν).comp continuous_empiricalProbabilityMeasure

theorem measurable_boundedLipschitzDist_empirical (ν : ProbabilityMeasure ℂ) :
    Measurable (fun A : Matrix ι ι ℂ => boundedLipschitzDist (empiricalEigenvalueMeasure A) (ν : Measure ℂ)) :=
  (continuous_boundedLipschitzDist_empirical ν).measurable

end EllipticLaw
