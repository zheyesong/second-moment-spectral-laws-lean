module

public import EllipticLaw.Section4.CFCStateSpectralMeasure

/-! # Fixed spectral-measure formulas for logarithmic regularization

The spectral measure belongs to the fixed nonnegative operator X. The scalar
shift varies inside the logarithm and inverse, preparing height differentiation.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem positive_spectrum_shift_pos {X : A} (hX : 0 ≤ X) {s : ℝ} (hs : 0 < s)
    {t : ℝ} (ht : t ∈ spectrum ℝ X) : 0 < t + s :=
  add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hX ht) hs

theorem positive_spectrum_log_shift_continuousOn {X : A} (hX : 0 ≤ X)
    {s : ℝ} (hs : 0 < s) : ContinuousOn (fun t : ℝ => Real.log (t + s)) (spectrum ℝ X) :=
  (continuousOn_id.add continuousOn_const).log (fun _ ht => (positive_spectrum_shift_pos hX hs ht).ne')

theorem cfc_positive_scalar_shift (X : A) (hX : IsSelfAdjoint X) (s : ℝ) :
    cfc (fun t : ℝ => t + s) X = X + algebraMap ℝ A s := by
  have h := cfc_add_const s (fun t : ℝ => t) X continuousOn_id hX
  rw [cfc_id' ℝ X hX] at h
  exact h

theorem cfc_log_positive_shift {X : A} (hX : 0 ≤ X) {s : ℝ} (hs : 0 < s) :
    cfc Real.log (X + algebraMap ℝ A s) = cfc (fun t : ℝ => Real.log (t + s)) X := by
  have hSelf : IsSelfAdjoint X := hX.isSelfAdjoint
  have hg : ContinuousOn Real.log ((fun t : ℝ => t + s) '' spectrum ℝ X) := by
    apply continuousOn_id.log
    rintro _ ⟨t, ht, rfl⟩
    exact (positive_spectrum_shift_pos hX hs ht).ne'
  have h := cfc_comp Real.log (fun t : ℝ => t + s) X hSelf hg
    (continuousOn_id.add continuousOn_const)
  rw [cfc_positive_scalar_shift X hSelf s] at h
  exact h.symm

theorem cfc_inverse_positive_shift {X : A} (hX : 0 ≤ X) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => 1 / (t + s)) X = Ring.inverse (X + algebraMap ℝ A s) := by
  have hSelf : IsSelfAdjoint X := hX.isSelfAdjoint
  have h := cfc_inv (fun t : ℝ => t + s) X
    (fun t ht => (positive_spectrum_shift_pos hX hs ht).ne')
    (continuousOn_id.add continuousOn_const) hSelf
  rw [cfc_positive_scalar_shift X hSelf s] at h
  simpa only [one_div] using h

theorem cfc_state_log_shift_integral (φ : A →P[ℂ] ℂ) {X : A} (hX : 0 ≤ X)
    {s : ℝ} (hs : 0 < s) :
    (φ (cfc Real.log (X + algebraMap ℝ A s))).re =
      ∫ t, Real.log ((t : ℝ) + s) ∂cfcStateSpectralMeasure φ hX.isSelfAdjoint := by
  rw [cfc_log_positive_shift hX hs]
  exact cfcStateSpectralMeasure_integral φ hX.isSelfAdjoint _ (positive_spectrum_log_shift_continuousOn hX hs)

theorem cfc_state_inverse_shift_integral (φ : A →P[ℂ] ℂ) {X : A} (hX : 0 ≤ X)
    {s : ℝ} (hs : 0 < s) :
    (φ (Ring.inverse (X + algebraMap ℝ A s))).re =
      ∫ t, 1 / ((t : ℝ) + s) ∂cfcStateSpectralMeasure φ hX.isSelfAdjoint := by
  rw [← cfc_inverse_positive_shift hX hs]
  exact cfcStateSpectralMeasure_integral φ hX.isSelfAdjoint _
    (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun t ht => (positive_spectrum_shift_pos hX hs ht).ne'))

end EllipticLaw.Section4
