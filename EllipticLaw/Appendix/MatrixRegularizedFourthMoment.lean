module

public import EllipticLaw.Appendix.RegularizedFourthMoment
public import EllipticLaw.Appendix.RegularizedLogDetDifferential

/-! # Lemma 3.3 with the concrete smooth matrix regularization

Smoothness and determinant domination are proved. The profile-dependent
squared-gradient estimate remains an explicit hypothesis.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matrix_regularized_fourthMoment_bound {d n : ℕ} (hn : 0 < n)
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C K ε η : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hη : 0 < η)
    {X : Coordinates d → Matrix (Fin n) (Fin n) ℂ} (hX : ContDiff ℝ 1 X) (z : ℂ)
    (hgrad : ∀ᵐ x ∂μ, ‖fderiv ℝ
      (fun y => regularizedLogDet (Matrix.scalar (Fin n) z - X y) η) x‖ ^ 2 ≤
        K * ε / ((n : ℝ) * η ^ 2))
    (hpositive : 0 < ∫ x, ‖characteristicDeterminant (X x) z‖ ^ 4 ∂μ) :
    Real.log (∫ x, ‖characteristicDeterminant (X x) z‖ ^ 4 ∂μ) / n ≤
      4 * (∫ x, regularizedLogDet (Matrix.scalar (Fin n) z - X x) η ∂μ) +
        4 * C * K * ε / η ^ 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hA : ContDiff ℝ 1 (fun x => Matrix.scalar (Fin n) z - X x) := contDiff_const.sub hX
  have hR := (contDiff_regularizedLogDet (ι := Fin n) 1 hη).comp hA
  have hD : Continuous (fun x => characteristicDeterminant (X x) z) := hA.continuous.matrix_det
  apply regularized_fourthMoment_normalized_bound μ hs hLSI hK hε hη
    (by exact_mod_cast hn) hR hgrad hD ?_ hpositive
  exact ae_of_all μ (fun x => by
    simpa only [Fintype.card_fin, characteristicDeterminant] using!
      det_norm_le_exp_regularizedLogDet (Matrix.scalar (Fin n) z - X x) hη)

end EllipticLaw
