module

public import EllipticLaw.Appendix.StarVariance

/-! # Appendix A.4: pointwise coefficient bounds for linear and bilinear forms -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem complex_sum_mul_norm_sq_le {α : Type*} [Fintype α] (a b : α → ℂ) :
    ‖∑ i, a i * b i‖ ^ 2 ≤ coefficientEnergy a * coefficientEnergy b := by
  have hn : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => a i * b i)
  calc
    _ ≤ (∑ i, ‖a i‖ * ‖b i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)

theorem realCoordinate_coefficientEnergy {d : ℕ} (x : Coordinates d) :
    coefficientEnergy (fun i => (x i : ℂ)) = ‖x‖ ^ 2 := by
  simp only [coefficientEnergy, EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_eq_abs]

theorem coordinateLinearForm_norm_sq_le {d : ℕ} (a : Fin d → ℂ) (x : Coordinates d) :
    ‖coordinateLinearForm a (fun i => x i)‖ ^ 2 ≤ coefficientEnergy a * ‖x‖ ^ 2 := by
  simpa only [coordinateLinearForm, realCoordinate_coefficientEnergy] using
    complex_sum_mul_norm_sq_le a (fun i => (x i : ℂ))

theorem coordinateBilinearForm_flat {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x : Coordinates d) (y : Coordinates e) :
    coordinateBilinearForm K x y = ∑ ik : Fin d × Fin e, K ik.1 ik.2 * ((x ik.1 : ℂ) * (y ik.2 : ℂ)) := by
  rw [Fintype.sum_prod_type]
  simp only [coordinateBilinearForm, mul_assoc]

theorem coordinateProduct_coefficientEnergy {d e : ℕ} (x : Coordinates d) (y : Coordinates e) :
    coefficientEnergy (fun ik : Fin d × Fin e => (x ik.1 : ℂ) * (y ik.2 : ℂ)) = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [coefficientEnergy, norm_mul, mul_pow, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum]
  rw [← realCoordinate_coefficientEnergy x, ← realCoordinate_coefficientEnergy y]
  rfl

theorem coordinateBilinearForm_norm_sq_le {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x : Coordinates d) (y : Coordinates e) :
    ‖coordinateBilinearForm K x y‖ ^ 2 ≤ coefficientEnergy (fun ik : Fin d × Fin e => K ik.1 ik.2) *
      (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [coordinateBilinearForm_flat]
  simpa only [coordinateProduct_coefficientEnergy] using
    complex_sum_mul_norm_sq_le (fun ik : Fin d × Fin e => K ik.1 ik.2)
      (fun ik => (x ik.1 : ℂ) * (y ik.2 : ℂ))

end EllipticLaw
