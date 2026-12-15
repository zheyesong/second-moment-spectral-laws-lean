module

public import EllipticLaw.Appendix.ParetoThreeMoments
public import EllipticLaw.Appendix.RealScalarInputLaws

/-! # A normalized admissible real law with infinite fourth moment -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def paretoThreeNormalization : ℝ := 2 / Real.sqrt 3

theorem paretoThreeNormalization_pos : 0 < paretoThreeNormalization := by
  unfold paretoThreeNormalization
  positivity

theorem paretoThreeNormalization_sq : paretoThreeNormalization ^ 2 = 4 / 3 := by
  unfold paretoThreeNormalization
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

def standardizedParetoThree (x : ℝ) : ℝ := paretoThreeNormalization * (x - 3 / 2)

theorem standardizedParetoThree_measurable : Measurable standardizedParetoThree := by
  unfold standardizedParetoThree
  fun_prop

def standardizedParetoThreeLaw : Measure ℝ := paretoThreeLaw.map standardizedParetoThree

instance standardizedParetoThreeLaw_probability : IsProbabilityMeasure standardizedParetoThreeLaw :=
  (Measure.isProbabilityMeasure_map_iff standardizedParetoThree_measurable.aemeasurable).mpr inferInstance

theorem paretoThree_centered_square_integrable :
    Integrable (fun x : ℝ => (x - 3 / 2) ^ 2) paretoThreeLaw := by
  have hh := (paretoThree_square_integrable.sub (paretoThree_id_integrable.const_mul 3)).add
    (integrable_const (9 / 4 : ℝ))
  convert hh using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem paretoThree_centered_secondMoment :
    (∫ x : ℝ, (x - 3 / 2) ^ 2 ∂paretoThreeLaw) = 3 / 4 := by
  have he : (fun x : ℝ => (x - 3 / 2) ^ 2) = (fun x => x ^ 2 - 3 * x + 9 / 4) := by
    funext x
    ring
  have hsub : Integrable (fun x : ℝ => x ^ 2 - 3 * x) paretoThreeLaw := by
    simpa only [Pi.sub_apply] using! paretoThree_square_integrable.sub (paretoThree_id_integrable.const_mul 3)
  rw [he, integral_add hsub
    (integrable_const _), integral_sub paretoThree_square_integrable (paretoThree_id_integrable.const_mul 3),
    integral_const_mul, paretoThree_secondMoment, paretoThree_mean, integral_const]
  norm_num

theorem standardizedParetoThree_integrable : Integrable standardizedParetoThree paretoThreeLaw := by
  exact (paretoThree_id_integrable.sub (integrable_const (3 / 2 : ℝ))).const_mul _

theorem standardizedParetoThree_square_integrable :
    Integrable (fun x => standardizedParetoThree x ^ 2) paretoThreeLaw := by
  have hh := paretoThree_centered_square_integrable.const_mul (paretoThreeNormalization ^ 2)
  simpa only [standardizedParetoThree, mul_pow] using hh

theorem standardizedParetoThree_mean : (∫ x, standardizedParetoThree x ∂paretoThreeLaw) = 0 := by
  unfold standardizedParetoThree
  rw [integral_const_mul, integral_sub paretoThree_id_integrable (integrable_const _),
    paretoThree_mean, integral_const]
  simp

theorem standardizedParetoThree_secondMoment :
    (∫ x, standardizedParetoThree x ^ 2 ∂paretoThreeLaw) = 1 := by
  simp_rw [standardizedParetoThree, mul_pow]
  rw [integral_const_mul, paretoThree_centered_secondMoment, paretoThreeNormalization_sq]
  norm_num

theorem standardizedParetoThreeLaw_bounded_density :
    ∃ B : ℝ≥0, standardizedParetoThreeLaw ≤ (B : ℝ≥0∞) • volume := by
  let a := paretoThreeNormalization
  have ha : 0 < a := paretoThreeNormalization_pos
  let B : ℝ≥0 := ⟨3 * |a⁻¹|, by positivity⟩
  refine ⟨B, ?_⟩
  have hm := Measure.map_mono paretoThree_bounded_density standardizedParetoThree_measurable
  rw [Measure.map_smul _ standardizedParetoThree_measurable.aemeasurable] at hm
  have hv : (volume : Measure ℝ).map standardizedParetoThree = ENNReal.ofReal |a⁻¹| • volume := by
    have he : standardizedParetoThree = (a * ·) ∘ (fun x : ℝ => x - 3 / 2) := rfl
    rw [he, ← Measure.map_map (by fun_prop : Measurable (a * ·)) (by fun_prop),
      map_sub_right_eq_self, Real.map_volume_mul_left ha.ne']
  rw [hv, smul_smul] at hm
  have hB : (B : ℝ≥0∞) = (3 : ℝ≥0∞) * ENNReal.ofReal |a⁻¹| := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rfl
  rw [hB]
  exact hm

def standardizedParetoScalarLaw : RealScalarLaw where
  law := standardizedParetoThreeLaw
  probability := inferInstance
  bounded_density := standardizedParetoThreeLaw_bounded_density
  integrable := (integrable_map_measure (by fun_prop) standardizedParetoThree_measurable.aemeasurable).mpr
    standardizedParetoThree_integrable
  centered := by
    rw [standardizedParetoThreeLaw, integral_map standardizedParetoThree_measurable.aemeasurable (by fun_prop)]
    exact standardizedParetoThree_mean
  square_integrable := (integrable_map_measure (by fun_prop) standardizedParetoThree_measurable.aemeasurable).mpr
    standardizedParetoThree_square_integrable
  variance := by
    rw [standardizedParetoThreeLaw, integral_map standardizedParetoThree_measurable.aemeasurable (by fun_prop)]
    exact standardizedParetoThree_secondMoment

theorem standardizedParetoThreeLaw_fourth_not_integrable :
    ¬ Integrable (fun y : ℝ => y ^ 4) standardizedParetoThreeLaw := by
  intro hi
  have hcomp : Integrable (fun x => standardizedParetoThree x ^ 4) paretoThreeLaw :=
    (integrable_map_measure (by fun_prop) standardizedParetoThree_measurable.aemeasurable).mp hi
  have hc : Integrable (fun x : ℝ => (x - 3 / 2) ^ 4) paretoThreeLaw := by
    have hh := hcomp.const_mul ((paretoThreeNormalization ^ 4)⁻¹)
    convert hh using 1
    funext x
    dsimp only [standardizedParetoThree]
    rw [mul_pow]
    field_simp [paretoThreeNormalization_pos.ne']
  have hm : Integrable (fun x : ℝ => 8 * ((x - 3 / 2) ^ 4 + (3 / 2 : ℝ) ^ 4)) paretoThreeLaw := by
    exact (hc.add (integrable_const _)).const_mul 8
  apply paretoThree_fourth_not_integrable
  apply hm.mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ x ^ 4)]
  have hh := (show Even (4 : ℕ) from by decide).add_pow_le (a := x - 3 / 2) (b := (3 / 2 : ℝ))
  norm_num only [show 4 - 1 = (3 : ℕ) by decide, show (2 : ℝ) ^ 3 = 8 by norm_num] at hh
  convert hh using 1 <;> ring

end EllipticLaw
