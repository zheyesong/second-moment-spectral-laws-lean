module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # The bounded-Lipschitz distance used in the conclusion of Section 3 -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

def BoundedLipschitzTest (E : Type*) [PseudoMetricSpace E] :=
  {f : BoundedContinuousFunction E ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}

instance boundedLipschitzTest_nonempty : Nonempty (BoundedLipschitzTest E) := by
  refine ⟨⟨0,?_,?_⟩⟩
  · norm_num
  · exact (LipschitzWith.const (0:ℝ)).weaken zero_le_one

def boundedLipschitzDist (μ ν : Measure E) : ℝ :=
  ⨆ f : BoundedLipschitzTest E, |(∫ x, f.1 x ∂μ)-(∫ x, f.1 x ∂ν)|

theorem boundedLipschitzTest_diff_le_two (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : BoundedLipschitzTest E) :
    |(∫ x, f.1 x ∂μ)-(∫ x, f.1 x ∂ν)| ≤ 2 := by
  have hμ := f.1.norm_integral_le_norm μ
  have hν := f.1.norm_integral_le_norm ν
  simp only [Real.norm_eq_abs] at hμ hν
  have h := abs_sub (∫ x, f.1 x ∂μ) (∫ x, f.1 x ∂ν)
  linarith [f.2.1]

theorem boundedLipschitzDist_le_two (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : boundedLipschitzDist μ ν ≤ 2 :=
  ciSup_le (boundedLipschitzTest_diff_le_two μ ν)

theorem boundedLipschitzDist_bddAbove (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range (fun f : BoundedLipschitzTest E => |(∫ x, f.1 x ∂μ)-(∫ x, f.1 x ∂ν)|)) :=
  ⟨2,by rintro _ ⟨f,rfl⟩; exact boundedLipschitzTest_diff_le_two μ ν f⟩

theorem integral_diff_le_boundedLipschitzDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : BoundedLipschitzTest E) :
    |(∫ x, f.1 x ∂μ)-(∫ x, f.1 x ∂ν)| ≤ boundedLipschitzDist μ ν :=
  le_ciSup (boundedLipschitzDist_bddAbove μ ν) f

theorem boundedLipschitzDist_nonneg (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ boundedLipschitzDist μ ν := by
  let f : BoundedLipschitzTest E := Classical.arbitrary _
  exact (abs_nonneg _).trans (integral_diff_le_boundedLipschitzDist μ ν f)

theorem boundedLipschitzDist_comm (μ ν : Measure E) : boundedLipschitzDist μ ν=boundedLipschitzDist ν μ := by
  unfold boundedLipschitzDist
  congr 1
  funext f
  exact abs_sub_comm _ _

theorem boundedLipschitzDist_self (μ : Measure E) : boundedLipschitzDist μ μ=0 := by
  simp only [boundedLipschitzDist,sub_self,abs_zero,ciSup_const]

theorem boundedLipschitzDist_triangle (μ ν κ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    boundedLipschitzDist μ κ ≤ boundedLipschitzDist μ ν+boundedLipschitzDist ν κ := by
  apply ciSup_le
  intro f
  exact (abs_sub_le (∫ x, f.1 x ∂μ) (∫ x, f.1 x ∂ν) (∫ x, f.1 x ∂κ)).trans
    (add_le_add (integral_diff_le_boundedLipschitzDist μ ν f) (integral_diff_le_boundedLipschitzDist ν κ f))

theorem abs_boundedLipschitzDist_sub_le (μ ν κ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] :
    |boundedLipschitzDist μ κ-boundedLipschitzDist ν κ| ≤ boundedLipschitzDist μ ν := by
  rw [abs_le]
  have h1 := boundedLipschitzDist_triangle μ ν κ
  have h2 := boundedLipschitzDist_triangle ν μ κ
  rw [boundedLipschitzDist_comm ν μ] at h2
  constructor <;> linarith

end EllipticLaw
