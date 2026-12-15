module

public import EllipticLaw.Appendix.RegularizedGradientBound
public import EllipticLaw.Appendix.MatrixRegularizedFourthMoment

/-! # Passing the matrix directional estimate to Euclidean input coordinates -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem continuousLinearMap_norm_square_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) {G : ℝ} (hG : 0 ≤ G)
    (hb : ∀ h, ‖L h‖ ^ 2 ≤ G * ‖h‖ ^ 2) : ‖L‖ ^ 2 ≤ G := by
  have hnorm : ‖L‖ ≤ Real.sqrt G := by
    apply L.opNorm_le_bound (Real.sqrt_nonneg G)
    intro h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg G) (norm_nonneg h))).mp
    rw [mul_pow, Real.sq_sqrt hG]
    exact hb h
  have hh := pow_le_pow_left₀ (norm_nonneg L) hnorm 2
  rwa [Real.sq_sqrt hG] at hh

theorem matrixFrobeniusSq_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℂ) : matrixFrobeniusSq (-H) = matrixFrobeniusSq H := by
  simp only [matrixFrobeniusSq, Matrix.neg_apply, norm_neg]

theorem regularizedLogDet_input_gradient_bound {d n : ℕ} (hn : 0 < n)
    {X : Coordinates d → Matrix (Fin n) (Fin n) ℂ} (hX : ContDiff ℝ 1 X)
    (z : ℂ) {η K ε : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (x : Coordinates d)
    (hinput : ∀ h : Coordinates d, matrixFrobeniusSq (fderiv ℝ X x h) ≤ K * ε * ‖h‖ ^ 2) :
    ‖fderiv ℝ (fun y => regularizedLogDet (Matrix.scalar (Fin n) z - X y) η) x‖ ^ 2 ≤
      K * ε / (4 * η ^ 2 * n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hdX := (hX.differentiable (by norm_num) x).hasFDerivAt
  have hdA : HasFDerivAt (fun y => Matrix.scalar (Fin n) z - X y) (-fderiv ℝ X x) x := by
    simpa only [zero_sub] using! (hasFDerivAt_const (Matrix.scalar (Fin n) z) x).sub hdX
  have hdR := ((contDiff_regularizedLogDet (ι := Fin n) 1 hη).differentiable (by norm_num)
    (Matrix.scalar (Fin n) z - X x)).hasFDerivAt
  have hchain := hdR.comp x hdA
  have he := hchain.fderiv
  dsimp only [Function.comp_def] at he
  apply continuousLinearMap_norm_square_le _ (show (0 : ℝ) ≤ K * ε / (4 * η ^ 2 * n) by positivity)
  intro h
  rw [he, ContinuousLinearMap.comp_apply, neg_apply]
  have hb := fderiv_regularizedLogDet_direction_bound
    (Matrix.scalar (Fin n) z - X x) (-fderiv ℝ X x h) hη
  rw [matrixFrobeniusSq_neg, Fintype.card_fin] at hb
  calc
    _ ≤ matrixFrobeniusSq (fderiv ℝ X x h) / (4 * η ^ 2 * n) := hb
    _ ≤ (K * ε * ‖h‖ ^ 2) / (4 * η ^ 2 * n) :=
      div_le_div_of_nonneg_right (hinput h) (by positivity)
    _ = _ := by ring

theorem matrix_regularized_fourthMoment_bound_of_input {d n : ℕ} (hn : 0 < n)
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B C K ε η : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) (hLSI : HasLogSobolev μ C)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hη : 0 < η)
    {X : Coordinates d → Matrix (Fin n) (Fin n) ℂ} (hX : ContDiff ℝ 1 X) (z : ℂ)
    (hinput : ∀ᵐ x ∂μ, ∀ h : Coordinates d,
      matrixFrobeniusSq (fderiv ℝ X x h) ≤ K * ε * ‖h‖ ^ 2)
    (hpositive : 0 < ∫ x, ‖characteristicDeterminant (X x) z‖ ^ 4 ∂μ) :
    Real.log (∫ x, ‖characteristicDeterminant (X x) z‖ ^ 4 ∂μ) / n ≤
      4 * (∫ x, regularizedLogDet (Matrix.scalar (Fin n) z - X x) η ∂μ) + C * K * ε / η ^ 2 := by
  have hgrad : ∀ᵐ x ∂μ, ‖fderiv ℝ
      (fun y => regularizedLogDet (Matrix.scalar (Fin n) z - X y) η) x‖ ^ 2 ≤
      (K / 4) * ε / ((n : ℝ) * η ^ 2) := by
    filter_upwards [hinput] with x hx
    have hh := regularizedLogDet_input_gradient_bound hn hX z hη hK hε x hx
    convert hh using 1
    ring
  have hh := matrix_regularized_fourthMoment_bound hn μ hs hLSI
    (show 0 ≤ K / 4 by positivity) hε hη hX z hgrad hpositive
  convert hh using 1
  ring

end EllipticLaw
