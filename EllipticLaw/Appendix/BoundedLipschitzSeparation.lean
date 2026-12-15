module

public import EllipticLaw.Appendix.BoundedLipschitzProkhorov
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Distance ramps and separation of probability measures

A distance ramp is bounded, continuous and one-Lipschitz. Comparing its
expectations controls the measures of sets and their metric thickenings.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

def distanceRamp (s : Set E) (δ : ℝ) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (δ-infDist x s),by fun_prop⟩ (2*|δ|) (by
      intro x y
      have hr (z : E) : 0 ≤ max 0 (δ-infDist z s) ∧ max 0 (δ-infDist z s) ≤ |δ| := by
        refine ⟨le_max_left _ _,max_le (abs_nonneg _) ?_⟩
        linarith [infDist_nonneg (s := s) (x := z),le_abs_self δ]
      change |max 0 (δ-infDist x s)-max 0 (δ-infDist y s)| ≤ 2*|δ|
      rw [abs_le]
      constructor <;> linarith [(hr x).1,(hr x).2,(hr y).1,(hr y).2,abs_nonneg δ])

theorem distanceRamp_apply (s : Set E) (δ : ℝ) (x : E) :
    distanceRamp s δ x=max 0 (δ-infDist x s) := rfl

theorem distanceRamp_nonneg (s : Set E) (δ : ℝ) (x : E) : 0 ≤ distanceRamp s δ x :=
  le_max_left _ _

theorem distanceRamp_le {δ : ℝ} (hδ : 0 ≤ δ) (s : Set E) (x : E) : distanceRamp s δ x ≤ δ := by
  exact max_le hδ (sub_le_self δ infDist_nonneg)

theorem distanceRamp_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (s : Set E) : ‖distanceRamp s δ‖ ≤ δ := by
  apply BoundedContinuousFunction.norm_le hδ |>.mpr
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (distanceRamp_nonneg s δ x)]
  exact distanceRamp_le hδ s x

theorem distanceRamp_lipschitz (s : Set E) (δ : ℝ) : LipschitzWith 1 (distanceRamp s δ) := by
  have hh : LipschitzWith 1 (fun x => δ-infDist x s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hi := (lipschitz_infDist_pt s).dist_le_mul x y
    rw [Real.dist_eq] at hi
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    exact hi
  exact hh.const_max 0

theorem distanceRamp_eq_of_mem {s : Set E} {δ : ℝ} (hδ : 0 ≤ δ) {x : E} (hx : x∈s) :
    distanceRamp s δ x=δ := by
  rw [distanceRamp_apply,infDist_zero_of_mem hx,sub_zero,max_eq_right hδ]

theorem distanceRamp_eq_zero_of_notMem_thickening {s : Set E} (hs : s.Nonempty)
    {δ : ℝ} {x : E} (hx : x∉thickening δ s) : distanceRamp s δ x=0 := by
  have hh : δ ≤ infDist x s := not_lt.mp (fun h => hx ((mem_thickening_iff_infDist_lt hs).mpr h))
  exact max_eq_left (sub_nonpos.mpr hh)

theorem distanceRamp_integral_lower (μ : Measure E) [IsProbabilityMeasure μ]
    {s : Set E} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ*μ.real s ≤ ∫ x, distanceRamp s δ x ∂μ := by
  have hh := integral_mono ((integrable_const δ).indicator hs) ((distanceRamp s δ).integrable μ)
    (fun x => by
      by_cases hx : x∈s
      · rw [indicator_of_mem hx,distanceRamp_eq_of_mem hδ hx]
      · rw [indicator_of_notMem hx]
        exact distanceRamp_nonneg s δ x)
  rw [integral_indicator_const δ hs] at hh
  simpa only [smul_eq_mul,mul_comm] using! hh

theorem distanceRamp_integral_upper (μ : Measure E) [IsProbabilityMeasure μ]
    {s : Set E} (hs : s.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ x, distanceRamp s δ x ∂μ) ≤ δ*μ.real (thickening δ s) := by
  have hm : MeasurableSet (thickening δ s) := isOpen_thickening.measurableSet
  have hh := integral_mono ((distanceRamp s δ).integrable μ) ((integrable_const δ).indicator hm)
    (fun x => by
      by_cases hx : x∈thickening δ s
      · rw [indicator_of_mem hx]
        exact distanceRamp_le hδ s x
      · rw [indicator_of_notMem hx,distanceRamp_eq_zero_of_notMem_thickening hs hx])
  rw [integral_indicator_const δ hm] at hh
  simpa only [smul_eq_mul,mul_comm] using! hh

theorem probability_real_le_thickening_of_boundedLipschitz
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : boundedLipschitzDist μ ν ≤ δ^2) {s : Set E} (hs : MeasurableSet s) :
    μ.real s ≤ ν.real (thickening δ s)+δ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [measureReal_empty,thickening_empty]
    positivity
  let f : BoundedLipschitzTest E :=
    ⟨distanceRamp s δ,(distanceRamp_norm_le hδ.le s).trans hδ1,distanceRamp_lipschitz s δ⟩
  have hdiff := (le_abs_self _).trans ((integral_diff_le_boundedLipschitzDist μ ν f).trans hb)
  have hlo := distanceRamp_integral_lower μ hs hδ.le
  have hhi := distanceRamp_integral_upper ν hne hδ.le
  change (∫ x, distanceRamp s δ x ∂μ)-(∫ x, distanceRamp s δ x ∂ν) ≤ δ^2 at hdiff
  nlinarith

theorem levyProkhorovEDist_le_of_boundedLipschitzDist_le_sq
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : boundedLipschitzDist μ ν ≤ δ^2) : levyProkhorovEDist μ ν ≤ ENNReal.ofReal δ := by
  apply sInf_le
  intro s hs
  have h1 := ENNReal.ofReal_le_ofReal
    (probability_real_le_thickening_of_boundedLipschitz μ ν hδ hδ1 hb hs)
  have h2 := ENNReal.ofReal_le_ofReal
    (probability_real_le_thickening_of_boundedLipschitz ν μ hδ hδ1
      (by rwa [boundedLipschitzDist_comm]) hs)
  simp only [ENNReal.ofReal_add measureReal_nonneg hδ.le] at h1 h2
  rw [ofReal_measureReal (by finiteness),ofReal_measureReal (by finiteness)] at h1
  rw [ofReal_measureReal (by finiteness),ofReal_measureReal (by finiteness)] at h2
  simp only [ENNReal.toReal_ofReal hδ.le]
  exact ⟨h1,h2⟩

theorem levyProkhorovDist_le_sqrt_boundedLipschitzDist
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    levyProkhorovDist μ ν ≤ Real.sqrt (boundedLipschitzDist μ ν) := by
  have hOne : levyProkhorovDist μ ν ≤ 1 := by
    have hh := levyProkhorovEDist_le_max_measure_univ μ ν
    simp only [measure_univ,max_self] at hh
    have ht := ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠∞) hh
    simpa only [ENNReal.toReal_one] using! ht
  have hsq := Real.sq_sqrt (boundedLipschitzDist_nonneg μ ν)
  have hsn := Real.sqrt_nonneg (boundedLipschitzDist μ ν)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := Real.sqrt (boundedLipschitzDist μ ν)+ε
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  by_cases hδ1 : δ ≤ 1
  · have hb : boundedLipschitzDist μ ν ≤ δ^2 := by dsimp only [δ]; nlinarith
    have hh := levyProkhorovEDist_le_of_boundedLipschitzDist_le_sq μ ν hδ hδ1 hb
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    simpa only [ENNReal.toReal_ofReal hδ.le] using! ht
  · exact hOne.trans (le_of_lt (lt_of_not_ge hδ1))

theorem boundedLipschitzDist_eq_zero_iff [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boundedLipschitzDist μ ν=0 ↔ μ=ν := by
  constructor
  · intro h
    have hl := levyProkhorovDist_le_sqrt_boundedLipschitzDist μ ν
    rw [h,Real.sqrt_zero] at hl
    have hz : levyProkhorovDist μ ν=0 := le_antisymm hl ENNReal.toReal_nonneg
    let pμ := μ.toProbabilityMeasure
    let pν := ν.toProbabilityMeasure
    have hd : dist (LevyProkhorov.ofMeasure pμ) (LevyProkhorov.ofMeasure pν)=0 := hz
    have he := dist_eq_zero.mp hd
    exact congrArg (fun p : LevyProkhorov (ProbabilityMeasure E) => (p.toMeasure:Measure E)) he
  · rintro rfl
    exact boundedLipschitzDist_self μ

end EllipticLaw
