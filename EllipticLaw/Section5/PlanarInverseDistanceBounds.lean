module

public import EllipticLaw.Section5.SymmetricRegularizationBounds
public import EllipticLaw.Appendix.PlanarLogKernel

/-! # A finite-area inverse-distance estimate for uniform regularization removal

The constant is sufficient for local L1 convergence; it avoids optimizing the
disk rearrangement bound and is uniform in the singularity's location.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def planarInverseExcessConstant : ℝ := Real.pi * ∫ t : ℝ in Ioi 0, (t + 1) ^ (-2 : ℝ)

theorem inverse_norm_le_one_add_excess (z : ℂ) :
    1 / ‖z‖ ≤ 1 + negativeMomentExcess 1 z := by
  have hh := le_max_right 0 (‖z‖⁻¹ - 1)
  simpa only [negativeMomentExcess, Real.rpow_neg_one, one_div] using
    (show ‖z‖⁻¹ ≤ 1 + max 0 (‖z‖⁻¹ - 1) by linarith)

theorem inverse_distance_finite_area_bound (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] (w : ℂ) :
    IntegrableOn (fun z : ℂ => 1 / ‖z - w‖) E ∧
      (∫ z in E, 1 / ‖z - w‖) ≤ volume.real E + planarInverseExcessConstant := by
  have hGlobal := planar_inverse_excess_integrable_bound w
  have hExc := hGlobal.1.mono_measure (Measure.restrict_le_self (s := E))
  have hExcBound : (∫ z in E, negativeMomentExcess 1 (z - w)) ≤ planarInverseExcessConstant :=
    (integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun z => le_max_left _ _)) hGlobal.1).trans hGlobal.2
  have hDom : Integrable (fun z : ℂ => 1 + negativeMomentExcess 1 (z - w)) (volume.restrict E) :=
    (integrable_const 1).add hExc
  have hInv : Integrable (fun z : ℂ => 1 / ‖z - w‖) (volume.restrict E) := by
    have hm : Measurable (fun z : ℂ => 1 / ‖z - w‖) := by fun_prop
    apply hDom.mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖z - w‖)]
      exact inverse_norm_le_one_add_excess (z - w))
  refine ⟨hInv, ?_⟩
  have hh := integral_mono_ae hInv hDom (ae_of_all _ (fun z => inverse_norm_le_one_add_excess (z - w)))
  rw [integral_add (integrable_const 1) hExc] at hh
  have hOne : (∫ z in E, (1 : ℝ)) = volume.real E := by
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
  rw [hOne] at hh
  linarith

theorem symmetric_height_derivative_finite_area_bound {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ι → ℂ) (E : Set ℂ)
    [IsFiniteMeasure ((volume : Measure ℂ).restrict E)] :
    IntegrableOn (symmetricHeightDerivativeBound a) E ∧
      (∫ z in E, symmetricHeightDerivativeBound a z) ≤
        (volume.real E + planarInverseExcessConstant) / 2 := by
  have hInv (i : ι) := inverse_distance_finite_area_bound E (a i)
  have hTerm (i : ι) : Integrable (fun z : ℂ => 1 / (2 * ‖z - a i‖)) (volume.restrict E) := by
    convert (hInv i).1.const_mul (1 / 2 : ℝ) using 1
    funext z
    ring
  have hTermBound (i : ι) : (∫ z in E, 1 / (2 * ‖z - a i‖)) ≤
      (volume.real E + planarInverseExcessConstant) / 2 := by
    have hh := mul_le_mul_of_nonneg_left (hInv i).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    convert hh using 1
    · rw [← integral_const_mul]
      congr 1
      funext z
      ring
    · ring
  have hSum : Integrable (fun z : ℂ => ∑ i, 1 / (2 * ‖z - a i‖)) (volume.restrict E) :=
    integrable_finset_sum _ (fun i _ => hTerm i)
  refine ⟨hSum.const_mul _, ?_⟩
  unfold symmetricHeightDerivativeBound
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hTerm i)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hTermBound i)
  have hh := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (show (Fintype.card ι : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)] using hh

end EllipticLaw.Section5
