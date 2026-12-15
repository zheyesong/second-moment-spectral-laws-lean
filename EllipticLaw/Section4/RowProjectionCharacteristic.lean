module

public import EllipticLaw.Section4.ComplexProjectionEnergy
public import EllipticLaw.Appendix.WeightedCharacteristicBounds

/-! # The characteristic function of a small-coefficient row projection -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def rowLinearForm {ι : Type*} [Fintype ι] (b : ι → ℂ) (x : ι → ℂ) : ℂ := ∑ j, b j * x j

theorem rowLinearForm_measurable {ι : Type*} [Fintype ι] (b : ι → ℂ) : Measurable (rowLinearForm b) := by
  unfold rowLinearForm
  fun_prop

def rowProjectionLaw {ι : Type*} [Fintype ι] (L : CenteredUnitLaw) (b : ι → ℂ) (c : Bool) : Measure ℝ :=
  (rowMeasure L ι).map (fun x => complexProjection c (rowLinearForm b x))

instance rowProjectionLaw_probability {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (b : ι → ℂ) (c : Bool) : IsProbabilityMeasure (rowProjectionLaw L b c) :=
  (Measure.isProbabilityMeasure_map_iff
    ((complexProjection_measurable c).comp (rowLinearForm_measurable b)).aemeasurable).mpr inferInstance

theorem rowProjection_charFun_prod {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (b : ι → ℂ) (c : Bool) (t : ℝ) :
    charFun (rowProjectionLaw L b c) t =
      ∏ j, charFun (L.law.map (fun z => complexProjection c (b j * z))) t := by
  have hY (j : ι) : Measurable (fun z : ℂ => complexProjection c (b j * z)) :=
    (complexProjection_measurable c).comp (by fun_prop)
  have hi : iIndepFun (fun j (x : ι → ℂ) => complexProjection c (b j * x j)) (rowMeasure L ι) :=
    iIndepFun_pi (μ := fun _ => L.law) (fun j => (hY j).aemeasurable)
  have hh := congrFun (hi.charFun_map_fun_sum_eq_prod
    (fun j => ((hY j).comp (measurable_pi_apply j)).aemeasurable)) t
  simp only [Finset.prod_apply, Function.comp_apply] at hh
  have he : (fun x => complexProjection c (rowLinearForm b x)) =
      (fun x => ∑ j, complexProjection c (b j * x j)) := by
    funext x
    exact complexProjection_sum c _
  unfold rowProjectionLaw
  rw [he, hh]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  change (Measure.pi (fun _ : ι => L.law)).map
    ((fun z => complexProjection c (b j * z)) ∘ (fun x => x j)) = _
  rw [← Measure.map_map (hY j) (measurable_pi_apply j), (measurePreserving_eval (fun _ : ι => L.law) j).map_eq]

theorem rowProjection_charFun_gaussian {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) (b : ι → ℂ) (c : Bool) {B t : ℝ}
    (hB : ∀ j, ‖b j‖ ≤ B) (ht : |t| * (4 * B) ≤ Real.pi) :
    ‖charFun (rowProjectionLaw L b c) t‖ ≤
      Real.exp (-((∑ j, truncatedDifferenceEnergy L.law
        (fun z => complexProjection c (b j * z)) complexDifferenceWindow) / Real.pi ^ 2) * t ^ 2) := by
  rw [rowProjection_charFun_prod, norm_prod]
  calc
    _ ≤ ∏ j, Real.exp (-(truncatedDifferenceEnergy L.law
        (fun z => complexProjection c (b j * z)) complexDifferenceWindow / Real.pi ^ 2) * t ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro j _; positivity
      · intro j _
        apply truncated_difference_charFun_gaussian L.law _
          ((complexProjection_measurable c).comp (by fun_prop)) _ complexDifferenceWindow_measurable
          (by positivity) (complexProjection_difference_bound c (b j))
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB j) (by norm_num : (0 : ℝ) ≤ 4))
          (abs_nonneg t)).trans ht
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div]

theorem exists_rowProjection_uniform_gaussian {ι : Type*} [Fintype ι]
    (L : CenteredUnitLaw) {r₀ : ℝ} (hr₀ : 0 < r₀) (hQ : concentrationFunction L.law r₀ ≤ 1 / 2)
    (b : ι → ℂ) (hb : ∑ j, ‖b j‖ ^ 2 = 1) {B : ℝ} (hB : ∀ j, ‖b j‖ ≤ B) :
    ∃ c : Bool, ∀ t : ℝ, |t| * (4 * B) ≤ Real.pi →
      ‖charFun (rowProjectionLaw L b c) t‖ ≤ Real.exp (-(r₀ ^ 2 / (8 * Real.pi ^ 2)) * t ^ 2) := by
  obtain ⟨c, hc⟩ := exists_complexProjection_energy_lower L hr₀ hQ b hb
  refine ⟨c, fun t ht => (rowProjection_charFun_gaussian L b c hB ht).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hh := div_le_div_of_nonneg_right hc (sq_nonneg Real.pi)
  have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg t)
  have he : r₀ ^ 2 / 8 / Real.pi ^ 2 = r₀ ^ 2 / (8 * Real.pi ^ 2) := by ring
  rw [he] at hm
  linarith

end EllipticLaw.Section4
