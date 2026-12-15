module

public import EllipticLaw.Appendix.GaussianDensity
public import EllipticLaw.Appendix.CoordinateLinearForms
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Scalar real inputs and their independent Euclidean coordinate laws -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure RealScalarLaw where
  law : Measure ℝ
  probability : IsProbabilityMeasure law
  bounded_density : ∃ B : ℝ≥0, law ≤ (B : ℝ≥0∞) • volume
  integrable : Integrable (fun x : ℝ => x) law
  centered : (∫ x : ℝ, x ∂law) = 0
  square_integrable : Integrable (fun x : ℝ => x ^ 2) law
  variance : (∫ x : ℝ, x ^ 2 ∂law) = 1

attribute [instance] RealScalarLaw.probability

def realProductCoordinateLaw (μ : Measure ℝ) (d : ℕ) : Measure (Coordinates d) :=
  (Measure.pi (fun _ : Fin d => μ)).map (WithLp.toLp 2)

instance realProductCoordinateLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℕ) :
    IsProbabilityMeasure (realProductCoordinateLaw μ d) := by
  unfold realProductCoordinateLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem realProductCoordinateLaw_bounded_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∃ B : ℝ≥0, μ ≤ (B : ℝ≥0∞) • volume) (d : ℕ) :
    ∃ B : ℝ≥0, realProductCoordinateLaw μ d ≤ (B : ℝ≥0∞) • volume := by
  obtain ⟨B, hB⟩ := finite_product_bounded_density μ hμ d
  refine ⟨B, ?_⟩
  have hm := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have hh := Measure.map_mono hB hm
  rw [Measure.map_smul _ hm.aemeasurable, (PiLp.volume_preserving_toLp (Fin d)).map_eq] at hh
  exact hh

theorem realProductCoordinateLaw_ofLp_measurePreserving (μ : Measure ℝ) (d : ℕ) :
    MeasurePreserving (WithLp.ofLp : Coordinates d → (Fin d → ℝ))
      (realProductCoordinateLaw μ d) (Measure.pi (fun _ : Fin d => μ)) := by
  refine ⟨(PiLp.volume_preserving_ofLp (Fin d)).measurable, ?_⟩
  rw [realProductCoordinateLaw, Measure.map_map
    (PiLp.volume_preserving_ofLp (Fin d)).measurable (PiLp.volume_preserving_toLp (Fin d)).measurable]
  simpa only [Function.comp_def, WithLp.ofLp_toLp] using!
    Measure.map_id (μ := Measure.pi (fun _ : Fin d => μ))

theorem realProductCoordinateLaw_eval_measurePreserving (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (d : ℕ) (i : Fin d) :
    MeasurePreserving (fun x : Coordinates d => x i) (realProductCoordinateLaw μ d) μ :=
  (measurePreserving_eval (fun _ : Fin d => μ) i).comp
    (realProductCoordinateLaw_ofLp_measurePreserving μ d)

theorem realProductCoordinateLaw_two_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Coordinates 2 => (x 0, x 1))
      (realProductCoordinateLaw μ 2) (μ.prod μ) := by
  have hh := (measurePreserving_finTwoArrow μ).comp
    (realProductCoordinateLaw_ofLp_measurePreserving μ 2)
  exact hh

def realCoordinateLabel (d : ℕ) (i : Fin d) : Coordinates d →ₗ[ℝ] ℂ :=
  coordinateFormLinearMap (fun j => if j = i then 1 else 0)

theorem realCoordinateLabel_apply (d : ℕ) (i : Fin d) (x : Coordinates d) :
    realCoordinateLabel d i x = (x i : ℂ) := by
  simp [realCoordinateLabel, coordinateFormLinearMap, coordinateLinearForm]

theorem RealScalarLaw.coordinateLabel_integrable (L : RealScalarLaw) (d : ℕ) (i : Fin d) :
    Integrable (realCoordinateLabel d i) (realProductCoordinateLaw L.law d) := by
  have hci : Integrable (fun x : ℝ => (x : ℂ)) L.law := L.integrable.ofReal
  have hh := (realProductCoordinateLaw_eval_measurePreserving L.law d i).integrable_comp_of_integrable
    hci
  change Integrable (fun x => realCoordinateLabel d i x) _
  simp_rw [realCoordinateLabel_apply]
  simpa only [Function.comp_def, realCoordinateLabel_apply] using! hh

theorem RealScalarLaw.coordinateLabel_mean (L : RealScalarLaw) (d : ℕ) (i : Fin d) :
    (∫ x, realCoordinateLabel d i x ∂realProductCoordinateLaw L.law d) = 0 := by
  simp_rw [realCoordinateLabel_apply]
  rw [integral_comp_measurePreserving (realProductCoordinateLaw_eval_measurePreserving L.law d i)
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => (x : ℂ)) L.law), integral_complex_ofReal, L.centered]
  rfl

theorem RealScalarLaw.coordinateLabel_square_integrable (L : RealScalarLaw) (d : ℕ) (i : Fin d) :
    Integrable (fun x => ‖realCoordinateLabel d i x‖ ^ 2) (realProductCoordinateLaw L.law d) := by
  have hh := (realProductCoordinateLaw_eval_measurePreserving L.law d i).integrable_comp_of_integrable
    L.square_integrable
  simpa only [Function.comp_def, realCoordinateLabel_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using! hh

theorem RealScalarLaw.coordinateLabel_secondMoment (L : RealScalarLaw) (d : ℕ) (i : Fin d) :
    (∫ x, ‖realCoordinateLabel d i x‖ ^ 2 ∂realProductCoordinateLaw L.law d) = 1 := by
  simp_rw [realCoordinateLabel_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_comp_measurePreserving (realProductCoordinateLaw_eval_measurePreserving L.law d i)
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) L.law)]
  exact L.variance

theorem RealScalarLaw.coordinatePair_product_mean (L : RealScalarLaw) :
    (∫ x, realCoordinateLabel 2 0 x * realCoordinateLabel 2 1 x ∂realProductCoordinateLaw L.law 2) = 0 := by
  simp_rw [realCoordinateLabel_apply]
  have hh := integral_comp_measurePreserving (realProductCoordinateLaw_two_measurePreserving L.law)
    (g := fun p : ℝ × ℝ => (p.1 : ℂ) * (p.2 : ℂ)) (by fun_prop)
  rw [hh, integral_prod_mul, integral_complex_ofReal, L.centered]
  norm_num

theorem RealScalarLaw.coordinatePair_mixed_integrable (L : RealScalarLaw) :
    Integrable (fun x => ‖realCoordinateLabel 2 0 x * realCoordinateLabel 2 1 x‖ ^ 2)
      (realProductCoordinateLaw L.law 2) := by
  have hi := L.square_integrable.mul_prod L.square_integrable
  have hh := (realProductCoordinateLaw_two_measurePreserving L.law).integrable_comp_of_integrable hi
  simpa only [Function.comp_def, realCoordinateLabel_apply, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] using! hh

theorem RealScalarLaw.coordinatePair_mixed_secondMoment (L : RealScalarLaw) :
    (∫ x, ‖realCoordinateLabel 2 0 x * realCoordinateLabel 2 1 x‖ ^ 2
      ∂realProductCoordinateLaw L.law 2) = 1 := by
  simp_rw [realCoordinateLabel_apply, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hh := integral_comp_measurePreserving (realProductCoordinateLaw_two_measurePreserving L.law)
    (g := fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 2) (by fun_prop)
  rw [hh]
  have hp := integral_prod_mul (μ := L.law) (ν := L.law) (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2)
  rw [L.variance] at hp
  simpa only [one_mul] using! hp

end EllipticLaw
