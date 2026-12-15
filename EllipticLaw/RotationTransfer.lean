module

public import EllipticLaw.Appendix.HorizontalRotation
public import EllipticLaw.Obligations
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # Transferring the almost-sure elliptic-law target back from horizontal covariance

This proves the rotation implication. The horizontal weak spectral law itself
remains an explicit hypothesis.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipticMeasure_ofReal_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ellipticMeasure (ρ : ℂ) = horizontalEllipticMeasure ρ := by
  simp [ellipticMeasure, Complex.arg_ofReal_of_nonneg hρ, abs_of_nonneg hρ]

theorem weak_spectral_convergence_inverse_rotation (τ : ℂ)
    (M : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hconv : ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure (horizontalRotationFactor τ • M n))
        atTop (nhds (∫ z, f z ∂horizontalEllipticMeasure ‖τ‖))) :
    ∀ f : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun n => ∫ z, f z ∂empiricalEigenvalueMeasure (M n))
        atTop (nhds (∫ z, f z ∂ellipticMeasure τ)) := by
  intro f
  let c := horizontalRotationFactor τ
  have hc : c ≠ 0 := unit_norm_complex_ne_zero (horizontalRotationFactor_norm τ)
  let g : C(ℂ, ℂ) := ⟨fun z => c⁻¹ * z, by fun_prop⟩
  have hn (n : ℕ) : (∫ z, f z ∂empiricalEigenvalueMeasure (M n)) =
      ∫ z, f (c⁻¹ * z) ∂empiricalEigenvalueMeasure (c • M n) := by
    rw [empiricalEigenvalueMeasure_inverse_rotation (M n) hc]
    exact integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable
  have ht : (∫ z, f z ∂ellipticMeasure τ) =
      ∫ z, f (c⁻¹ * z) ∂horizontalEllipticMeasure ‖τ‖ := by
    rw [ellipticMeasure_eq_map_inverse_horizontalRotation]
    exact integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable
  have hh := hconv (f.compContinuous g)
  simp_rw [hn]
  rw [ht]
  simpa only [BoundedContinuousFunction.compContinuous_apply, g, ContinuousMap.coe_mk] using! hh

theorem almostSureEllipticLaw_of_horizontal_rotation (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence)
    (hrot : Obligations.AlmostSureEllipticLaw
      (P.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau))
      (D.rotate (horizontalRotationFactor P.tau) (horizontalRotationFactor_norm P.tau)) S) :
    Obligations.AlmostSureEllipticLaw P D S := by
  intro Ω _ μ _ X hX hlaw
  let c := horizontalRotationFactor P.tau
  have hc : ‖c‖ = 1 := horizontalRotationFactor_norm P.tau
  have hXR (n : ℕ) : Measurable (fun w => c • X n w) := (hX n).const_smul c
  have hmap (n : ℕ) : Measure.map (fun w => c • X n w) μ =
      Measure.map (reciprocalMatrix (P.rotate c hc) (D.rotate c hc) (S.S n))
        (sampleMeasure (P.rotate c hc) (D.rotate c hc) (n + 1)) := by
    have hmScale : Measurable (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => c • M) := by fun_prop
    change Measure.map ((fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => c • M) ∘ X n) μ = _
    rw [← Measure.map_map hmScale (hX n), hlaw n,
      Measure.map_map hmScale (reciprocalMatrix_continuous P D (S.S n)).measurable,
      sampleMeasure_rotate]
    congr 1
    funext w
    exact (reciprocalMatrix_rotate P D c hc (S.S n) w).symm
  have hh := hrot Ω μ (fun n w => c • X n w) hXR hmap
  have ht : ellipticMeasure (P.rotate c hc).tau = horizontalEllipticMeasure P.rho := by
    rw [PairLaw.horizontal_rotation_tau]
    exact ellipticMeasure_ofReal_nonneg (norm_nonneg _)
  rw [ht] at hh
  filter_upwards [hh] with w hw
  exact weak_spectral_convergence_inverse_rotation P.tau (fun n => X n w) hw

end EllipticLaw
