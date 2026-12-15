module

public import EllipticLaw.Appendix.CoefficientPointwiseBounds

/-! # Appendix A.4: pointwise differences on a coupled star -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateLinearForm_sub {d : ℕ} (a : Fin d → ℂ) (x y : Coordinates d) :
    coordinateLinearForm a (fun i => x i) - coordinateLinearForm a (fun i => y i) =
      coordinateLinearForm a (fun i => (x - y) i) := by
  exact (map_sub (coordinateFormLinearMap a) x y).symm

theorem norm_add_sq_bound (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simpa only [sub_neg_eq_add, norm_neg] using norm_sub_sq_bound z (-w)

theorem coordinateLinearForm_difference_bound {d : ℕ} (a : Fin d → ℂ) (x y : Coordinates d) :
    ‖coordinateLinearForm a (fun i => x i) - coordinateLinearForm a (fun i => y i)‖ ^ 2 ≤
      coefficientEnergy a * ‖x - y‖ ^ 2 := by
  rw [coordinateLinearForm_sub]
  exact coordinateLinearForm_norm_sq_le a (x - y)

theorem pairLocalFunction_difference (P : PairLaw) (a : PairLocalCoefficients P)
    (x y : Coordinates P.dim) :
    pairLocalFunction P a x - pairLocalFunction P a y =
      coordinateLinearForm a.1 (fun i => (x - y) i) + a.2 * (P.U x * P.V x - P.U y * P.V y) := by
  have h := coordinateLinearForm_sub a.1 x y
  unfold pairLocalFunction
  rw [← h]
  ring

theorem pairLocalFunction_difference_bound (P : PairLaw) (a : PairLocalCoefficients P)
    (x y : Coordinates P.dim) :
    ‖pairLocalFunction P a x - pairLocalFunction P a y‖ ^ 2 ≤
      2 * localCoefficientEnergy a * (‖x - y‖ ^ 2 + ‖P.U x * P.V x - P.U y * P.V y‖ ^ 2) := by
  rw [pairLocalFunction_difference]
  have h := norm_add_sq_bound (coordinateLinearForm a.1 (fun i => (x - y) i))
    (a.2 * (P.U x * P.V x - P.U y * P.V y))
  rw [norm_mul, mul_pow] at h
  have hlin := coordinateLinearForm_norm_sq_le a.1 (x - y)
  have he : localCoefficientEnergy a = coefficientEnergy a.1 + ‖a.2‖ ^ 2 := rfl
  have hE1 : coefficientEnergy a.1 ≤ localCoefficientEnergy a := by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hE2 : ‖a.2‖ ^ 2 ≤ localCoefficientEnergy a := by rw [he]; linarith [coefficientEnergy_nonneg a.1]
  have hl := mul_le_mul_of_nonneg_right hE1 (sq_nonneg ‖x - y‖)
  have hq := mul_le_mul_of_nonneg_right hE2 (sq_nonneg ‖P.U x * P.V x - P.U y * P.V y‖)
  nlinarith

theorem coordinateBilinearForm_sub_left {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x x' : Coordinates d) (y : Coordinates e) :
    coordinateBilinearForm K (x - x') y = coordinateBilinearForm K x y - coordinateBilinearForm K x' y := by
  simp [coordinateBilinearForm, PiLp.sub_apply, Complex.ofReal_sub, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

theorem coordinateBilinearForm_sub_right {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x : Coordinates d) (y y' : Coordinates e) :
    coordinateBilinearForm K x (y - y') = coordinateBilinearForm K x y - coordinateBilinearForm K x y' := by
  simp [coordinateBilinearForm, PiLp.sub_apply, Complex.ofReal_sub, mul_sub,
    Finset.sum_sub_distrib]

theorem coordinateBilinearForm_difference {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x x' : Coordinates d) (y y' : Coordinates e) :
    coordinateBilinearForm K x y - coordinateBilinearForm K x' y' =
      coordinateBilinearForm K (x - x') y + coordinateBilinearForm K x' (y - y') := by
  rw [coordinateBilinearForm_sub_left, coordinateBilinearForm_sub_right]
  ring

theorem coordinateBilinearForm_difference_bound {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x x' : Coordinates d) (y y' : Coordinates e) :
    ‖coordinateBilinearForm K x y - coordinateBilinearForm K x' y'‖ ^ 2 ≤
      2 * coefficientEnergy (fun ik : Fin d × Fin e => K ik.1 ik.2) *
        (‖x - x'‖ ^ 2 * ‖y‖ ^ 2 + ‖x'‖ ^ 2 * ‖y - y'‖ ^ 2) := by
  rw [coordinateBilinearForm_difference]
  have h := norm_add_sq_bound (coordinateBilinearForm K (x - x') y)
    (coordinateBilinearForm K x' (y - y'))
  have hl := coordinateBilinearForm_norm_sq_le K (x - x') y
  have hr := coordinateBilinearForm_norm_sq_le K x' (y - y')
  nlinarith

end EllipticLaw
