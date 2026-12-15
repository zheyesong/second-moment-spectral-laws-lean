module

public import EllipticLaw.Section5.CircularRadialDistribution

/-! # A radial map producing a disk separated from an annulus

Here `α` is the squared contraction factor and `b` the squared outer edge of
the gap.  Thus the inner disk has squared radius `α * b`.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def annularGapMap (α b : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ^ 2 ≤ b then (Real.sqrt α : ℂ) * z else z

theorem annularGapMap_measurable (α b : ℝ) : Measurable (annularGapMap α b) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) measurable_id

theorem annularGapMap_norm_sq {α : ℝ} (hα : 0 ≤ α) (b : ℝ) (z : ℂ) :
    ‖annularGapMap α b z‖ ^ 2 = if ‖z‖ ^ 2 ≤ b then α * ‖z‖ ^ 2 else ‖z‖ ^ 2 := by
  by_cases hz : ‖z‖ ^ 2 ≤ b
  · simp only [annularGapMap, if_pos hz, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg α), mul_pow, Real.sq_sqrt hα]
  · simp only [annularGapMap, if_neg hz]

theorem annularGapMap_unit_rotation (α b : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    annularGapMap α b (u * z) = u * annularGapMap α b z := by
  simp only [annularGapMap, norm_mul, hu, one_mul]
  split_ifs <;> ring

def annularGapProbabilityMeasure (α b : ℝ) : ProbabilityMeasure ℂ :=
  circularProbabilityMeasure.map (annularGapMap α b)

theorem annularGapProbabilityMeasure_rotationInvariant (α b : ℝ) :
    RotationInvariant (annularGapProbabilityMeasure α b : Measure ℂ) := by
  intro u hu
  change Measure.map (fun z : ℂ => u * z)
    (Measure.map (annularGapMap α b) (circularProbabilityMeasure : Measure ℂ)) = _
  rw [Measure.map_map (by fun_prop) (annularGapMap_measurable α b)]
  have he : (fun z : ℂ => u * z) ∘ annularGapMap α b =
      annularGapMap α b ∘ (fun z => u * z) := by
    funext z
    exact (annularGapMap_unit_rotation α b hu z).symm
  rw [he, ← Measure.map_map (annularGapMap_measurable α b) (by fun_prop),
    circularProbabilityMeasure_rotationInvariant u hu]
  rfl

theorem annularGapMap_sublevel_inner {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hq : 0 ≤ q) (hqb : q ≤ α * b) :
    (annularGapMap α b) ⁻¹' {z : ℂ | ‖z‖ ^ 2 ≤ q} = {z : ℂ | ‖z‖ ^ 2 ≤ q / α} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_setOf_eq, annularGapMap_norm_sq hα.le]
  have hd : q / α * α = q := div_mul_cancel₀ q hα.ne'
  by_cases hz : ‖z‖ ^ 2 ≤ b
  · rw [if_pos hz, le_div_iff₀ hα, mul_comm]
  · rw [if_neg hz, le_div_iff₀ hα]
    constructor <;> intro hh <;> nlinarith

theorem annularGapMap_sublevel_gap {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hq : α * b ≤ q) (hqb : q ≤ b) :
    (annularGapMap α b) ⁻¹' {z : ℂ | ‖z‖ ^ 2 ≤ q} = {z : ℂ | ‖z‖ ^ 2 ≤ b} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_setOf_eq, annularGapMap_norm_sq hα.le]
  by_cases hz : ‖z‖ ^ 2 ≤ b
  · rw [if_pos hz]
    constructor
    · exact fun _ => hz
    · intro _
      exact (mul_le_mul_of_nonneg_left hz hα.le).trans hq
  · rw [if_neg hz]
    constructor
    · exact fun hh => hh.trans hqb
    · exact fun hh => False.elim (hz hh)

theorem annularGapMap_sublevel_outer {α b q : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hb : 0 < b) (hq : b ≤ q) :
    (annularGapMap α b) ⁻¹' {z : ℂ | ‖z‖ ^ 2 ≤ q} = {z : ℂ | ‖z‖ ^ 2 ≤ q} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_setOf_eq, annularGapMap_norm_sq hα.le]
  by_cases hz : ‖z‖ ^ 2 ≤ b
  · rw [if_pos hz]
    have hh : α * ‖z‖ ^ 2 ≤ q := by nlinarith [sq_nonneg ‖z‖]
    exact iff_of_true hh (hz.trans hq)
  · rw [if_neg hz]

end EllipticLaw.Section5
