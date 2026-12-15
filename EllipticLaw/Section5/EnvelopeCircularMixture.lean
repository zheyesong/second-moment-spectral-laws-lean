module

public import EllipticLaw.Section5.CircularRadiusScaling
public import EllipticLaw.Section5.AlmostEverywhereGridQuadrature
public import EllipticLaw.Section5.DiagonalCircularMixtures
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # The circular mixture is the actual law of b(X)Z for independent uniform X and disk Z -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators BoundedContinuousFunction
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def uniformUnitIntervalLaw : ProbabilityMeasure ℝ :=
  ⟨(volume : Measure ℝ).restrict (Ico (0 : ℝ) 1), ⟨by simp⟩⟩

def envelopeCircularMixture (b : ℝ → ℝ) : ProbabilityMeasure ℂ :=
  ProbabilityMeasure.map
    (⟨(uniformUnitIntervalLaw : Measure ℝ).prod (circularProbabilityMeasure : Measure ℂ),
      inferInstance⟩ : ProbabilityMeasure (ℝ × ℂ)) (fun p => (b p.1 : ℂ) * p.2)

def circularScaleTest (f : ℂ →ᵇ ℝ) (r : ℝ) : ℝ :=
  ∫ z, f ((r : ℂ) * z) ∂(circularProbabilityMeasure : Measure ℂ)

theorem circularScaleTest_continuous (f : ℂ →ᵇ ℝ) : Continuous (circularScaleTest f) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall (fun s => (by fun_prop : Continuous (fun z : ℂ => f ((s : ℂ) * z))).measurable.aestronglyMeasurable)
  · exact ⟨‖f‖, Eventually.of_forall (fun s => ae_of_all _ (fun z => f.norm_coe_le_norm _))⟩
  · exact ae_of_all _ (fun z => (by fun_prop : Continuous (fun s : ℝ => f ((s : ℂ) * z))).continuousAt.tendsto)

theorem circularScaleTest_bound (f : ℂ →ᵇ ℝ) (r : ℝ) : |circularScaleTest f r| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ (fun z => f.norm_coe_le_norm ((r : ℂ) * z)))).trans_eq (by simp)

theorem circularRadiusLaw_integral_scale {r : ℝ} (hr : 0 ≤ r) (f : ℂ →ᵇ ℝ) :
    (∫ z, f z ∂(circularRadiusLaw r : Measure ℂ)) = circularScaleTest f r := by
  rw [circularRadiusLaw_eq_unit_disk_map hr]
  exact integral_map (by fun_prop : Measurable (fun z : ℂ => (r : ℂ) * z)).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

theorem envelopeCircularMixture_integral (b : ℝ → ℝ)
    (hb : AEMeasurable b (uniformUnitIntervalLaw : Measure ℝ)) (f : ℂ →ᵇ ℝ) :
    (∫ z, f z ∂(envelopeCircularMixture b : Measure ℂ)) =
      ∫ x in Ico (0 : ℝ) 1, circularScaleTest f (b x) := by
  have hMap : AEMeasurable (fun p : ℝ × ℂ => (b p.1 : ℂ) * p.2)
      ((uniformUnitIntervalLaw : Measure ℝ).prod (circularProbabilityMeasure : Measure ℂ)) :=
    (Complex.measurable_ofReal.comp_aemeasurable hb.comp_fst).mul measurable_snd.aemeasurable
  change (∫ z, f z ∂Measure.map (fun p : ℝ × ℂ => (b p.1 : ℂ) * p.2)
    ((uniformUnitIntervalLaw : Measure ℝ).prod (circularProbabilityMeasure : Measure ℂ))) = _
  rw [integral_map hMap f.continuous.measurable.aestronglyMeasurable]
  have hInt : Integrable (fun p : ℝ × ℂ => f ((b p.1 : ℂ) * p.2))
      ((uniformUnitIntervalLaw : Measure ℝ).prod (circularProbabilityMeasure : Measure ℂ)) :=
    (integrable_const ‖f‖).mono'
      (f.continuous.measurable.comp_aemeasurable hMap).aestronglyMeasurable
      (ae_of_all _ (fun p => f.norm_coe_le_norm _))
  exact integral_prod _ hInt

theorem sampled_circular_mixtures_tendsto (b : ℝ → ℝ)
    (hb : ∀ x, 0 ≤ b x) {B : ℝ} (hBound : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ B)
    (hCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)), ContinuousAt b x) :
    Tendsto (fun n => diagonalCircularMixture (sampledEnvelope b n)) atTop
      (nhds (envelopeCircularMixture b)) := by
  have hMeas : AEMeasurable b (uniformUnitIntervalLaw : Measure ℝ) :=
    (ae_continuous_grid_quadrature b hBound hCont).1.aemeasurable
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [envelopeCircularMixture_integral b hMeas f]
  have hFCont : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)),
      ContinuousAt (fun x => circularScaleTest f (b x)) x := by
    filter_upwards [hCont] with x hx
    exact (circularScaleTest_continuous f).continuousAt.comp hx
  have hQuad := (ae_continuous_grid_quadrature (fun x => circularScaleTest f (b x))
    (fun x _ => circularScaleTest_bound f (b x)) hFCont).2
  have hEq (n : ℕ) : (∫ z, f z ∂(diagonalCircularMixture (sampledEnvelope b n) : Measure ℂ)) =
      (∑ i : Fin (n + 1), circularScaleTest f (b (i.val / (n + 1 : ℝ)))) / (n + 1 : ℝ) := by
    rw [diagonalCircularMixture, finiteProbabilityAverage_integral _ _ (fun i => f.integrable _)]
    simp only [circularRadiusLaw_integral_scale (hb _), sampledEnvelope, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one]
  simpa only [hEq] using hQuad

end EllipticLaw.Section5
