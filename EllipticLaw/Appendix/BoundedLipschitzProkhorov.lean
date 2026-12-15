module

public import EllipticLaw.Appendix.BoundedLipschitzDistance

/-! # A uniform comparison with the Lévy-Prokhorov metric

For probability measures, the bounded-Lipschitz distance is at most three times
the Lévy-Prokhorov distance. The proof uses the layer-cake formula and the
one-Lipschitz condition on every test function.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem probability_tail_integrableOn (μ : Measure E) [IsProbabilityMeasure μ]
    (g : E → ℝ) (R : ℝ) : IntegrableOn (fun t => μ.real {x | t ≤ g x}) (Ioc 0 R) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  · apply (Antitone.measurable (fun s t hst => ?_)).aestronglyMeasurable
    exact measureReal_mono (fun x hx => hst.trans hx)
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem probability_thickened_tail_integrableOn (μ : Measure E) [IsProbabilityMeasure μ]
    (g : E → ℝ) (δ R : ℝ) :
    IntegrableOn (fun t => μ.real (thickening δ {x | t ≤ g x})) (Ioc 0 R) := by
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  · apply (Antitone.measurable (fun s t hst => ?_)).aestronglyMeasurable
    exact measureReal_mono (thickening_subset_of_subset δ (fun x hx => hst.trans hx))
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem positive_lipschitz_integral_le_of_levyProkhorov (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 < δ)
    (hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ)
    (f : BoundedContinuousFunction E ℝ) (hfn : ∀ x, 0 ≤ f x) (hfb : ‖f‖ ≤ 2)
    (hLip : LipschitzWith 1 f) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν)+3*δ := by
  have h0 := f.integral_le_of_levyProkhorovEDist_lt μ ν hδ hLP (ae_of_all _ hfn)
  have hsubset (t : ℝ) : thickening δ {x | t ≤ f x} ⊆ {x | t ≤ f x+δ} := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    have hh := hLip.dist_le_mul x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hh
    have hf := (le_abs_self (f y-f x)).trans (by simpa only [abs_sub_comm] using! hh)
    change t ≤ f x+δ
    change t ≤ f y at hy
    linarith
  have h1 := setIntegral_mono (s := Ioc 0 ‖f‖)
    (probability_thickened_tail_integrableOn ν f δ ‖f‖)
    (probability_tail_integrableOn ν (fun x => f x+δ) ‖f‖)
    (fun t => measureReal_mono (hsubset t))
  have h2 := integral_mono_measure
    (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl (by linarith : ‖f‖ ≤ 2+δ)))
    (ae_of_all _ (fun _ => measureReal_nonneg))
    (probability_tail_integrableOn ν (fun x => f x+δ) (2+δ))
  have hi : Integrable (fun x => f x+δ) ν := (f.integrable ν).add (integrable_const δ)
  have hLayer := hi.integral_eq_integral_Ioc_meas_le (M := 2+δ)
    (ae_of_all _ (fun x => by change 0 ≤ f x+δ; linarith [hfn x]))
    (ae_of_all _ (fun x => by change f x+δ ≤ 2+δ; linarith [f.apply_le_norm x]))
  rw [← hLayer,integral_add (f.integrable ν) (integrable_const δ),integral_const,
    probReal_univ,one_smul] at h2
  have hmul := mul_le_mul_of_nonneg_left hfb hδ.le
  linarith

theorem boundedLipschitz_integral_sub_le_of_levyProkhorov [Nonempty E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ)
    (f : BoundedLipschitzTest E) :
    (∫ x, f.1 x ∂μ)-(∫ x, f.1 x ∂ν) ≤ 3*δ := by
  let g := f.1+BoundedContinuousFunction.const E 1
  have hgn (x : E) : 0 ≤ g x := by
    have hx := (f.1.norm_coe_le_norm x).trans f.2.1
    simp only [Real.norm_eq_abs] at hx
    change 0 ≤ f.1 x+1
    linarith [(abs_le.mp hx).1]
  have hgb : ‖g‖ ≤ 2 := by
    have hh := norm_add_le f.1 (BoundedContinuousFunction.const E 1)
    simp only [BoundedContinuousFunction.norm_const_eq,Real.norm_eq_abs,abs_one] at hh
    exact hh.trans (by linarith [f.2.1])
  have hgl : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := f.2.2.dist_le_mul x y
    simpa only [g,BoundedContinuousFunction.add_apply,BoundedContinuousFunction.const_apply,
      Real.dist_eq,add_sub_add_right_eq_sub] using! hh
  have hh := positive_lipschitz_integral_le_of_levyProkhorov μ ν hδ hLP g hgn hgb hgl
  change (∫ x, f.1 x+1 ∂μ) ≤ (∫ x, f.1 x+1 ∂ν)+3*δ at hh
  rw [integral_add (f.1.integrable μ) (integrable_const 1),
    integral_add (f.1.integrable ν) (integrable_const 1)] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  linarith

theorem boundedLipschitzDist_le_of_levyProkhorovEDist_lt [Nonempty E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ) :
    boundedLipschitzDist μ ν ≤ 3*δ := by
  apply ciSup_le
  intro f
  rw [abs_le]
  have h1 := boundedLipschitz_integral_sub_le_of_levyProkhorov μ ν hδ hLP f
  have hLP' : levyProkhorovEDist ν μ < ENNReal.ofReal δ := by
    rwa [levyProkhorovEDist_comm]
  have h2 := boundedLipschitz_integral_sub_le_of_levyProkhorov ν μ hδ hLP' f
  constructor <;> linarith

theorem boundedLipschitzDist_le_three_levyProkhorovDist [Nonempty E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boundedLipschitzDist μ ν ≤ 3*levyProkhorovDist μ ν := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := levyProkhorovDist μ ν+ε/3
  have hδ : 0 < δ := by
    have h : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
    dsimp only [δ]
    positivity
  have hLP : levyProkhorovEDist μ ν < ENNReal.ofReal δ := by
    apply (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top μ ν) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hδ.le]
    change levyProkhorovDist μ ν < δ
    dsimp only [δ]
    linarith
  have hh := boundedLipschitzDist_le_of_levyProkhorovEDist_lt μ ν hδ hLP
  dsimp only [δ] at hh
  linarith

end EllipticLaw
