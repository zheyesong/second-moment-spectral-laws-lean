module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Normalized matrix traces over a tracial C-star state -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def matrixTraceStateLinear (τ : A →L[ℂ] ℂ) : CStarMatrix ι ι A →ₗ[ℂ] ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) •
    (τ.toLinearMap.comp ((Matrix.traceLinearMap ι ℂ A).comp
      (CStarMatrix.ofMatrixₗ (m := ι) (n := ι) (A := A) (R := ℂ)).symm.toLinearMap))

theorem matrixTraceStateLinear_apply (τ : A →L[ℂ] ℂ) (X : CStarMatrix ι ι A) :
    matrixTraceStateLinear τ X = (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ (X i i) := by
  change (Fintype.card ι : ℂ)⁻¹ * τ (∑ i, X i i) = _
  rw [map_sum]

theorem matrixTraceStateLinear_norm_bound (τ : A →L[ℂ] ℂ) (X : CStarMatrix ι ι A) :
    ‖matrixTraceStateLinear τ X‖ ≤ ‖τ‖ * ‖X‖ := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [matrixTraceStateLinear_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hSum : ‖∑ i, τ (X i i)‖ ≤ (Fintype.card ι : ℝ) * (‖τ‖ * ‖X‖) := by
    calc
      _ ≤ ∑ i, ‖τ (X i i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖τ‖ * ‖X‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact (τ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left CStarMatrix.norm_entry_le_norm (norm_nonneg _))
      _ = _ := by simp
  calc
    (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, τ (X i i)‖ ≤
        (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (‖τ‖ * ‖X‖)) :=
      mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hn.le)
    _ = _ := by field_simp

def matrixTraceState (τ : A →L[ℂ] ℂ) : CStarMatrix ι ι A →L[ℂ] ℂ :=
  (matrixTraceStateLinear τ).mkContinuous ‖τ‖ (matrixTraceStateLinear_norm_bound τ)

theorem matrixTraceState_apply (τ : A →L[ℂ] ℂ) (X : CStarMatrix ι ι A) :
    matrixTraceState τ X = (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ (X i i) :=
  matrixTraceStateLinear_apply τ X

theorem matrixTraceState_one (τ : A →L[ℂ] ℂ) :
    matrixTraceState τ (1 : CStarMatrix ι ι A) = τ 1 := by
  rw [matrixTraceState_apply]
  simp only [CStarMatrix.one_apply, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem matrixTraceState_norm_bound (τ : A →L[ℂ] ℂ) (X : CStarMatrix ι ι A) :
    ‖matrixTraceState τ X‖ ≤ ‖τ‖ * ‖X‖ := matrixTraceStateLinear_norm_bound τ X

theorem matrixTraceState_tracial (τ : A →L[ℂ] ℂ)
    (hTrace : ∀ x y : A, τ (x * y) = τ (y * x)) (X Y : CStarMatrix ι ι A) :
    matrixTraceState τ (X * Y) = matrixTraceState τ (Y * X) := by
  rw [matrixTraceState_apply, matrixTraceState_apply]
  congr 1
  simp only [CStarMatrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact hTrace _ _

theorem matrixTraceState_star (τ : A →L[ℂ] ℂ)
    (hStar : ∀ x : A, τ (star x) = star (τ x)) (X : CStarMatrix ι ι A) :
    matrixTraceState τ (star X) = star (matrixTraceState τ X) := by
  rw [matrixTraceState_apply, matrixTraceState_apply]
  simp only [CStarMatrix.star_apply, hStar, star_mul, star_inv₀, star_natCast, star_sum]
  exact mul_comm _ _

theorem matrixTraceState_star_mul_re_nonneg (τ : A →L[ℂ] ℂ)
    (hPos : ∀ x : A, 0 ≤ (τ (star x * x)).re) (X : CStarMatrix ι ι A) :
    0 ≤ (matrixTraceState τ (star X * X)).re := by
  rw [matrixTraceState_apply]
  have hN : (Fintype.card ι : ℂ)⁻¹ = ((Fintype.card ι : ℝ)⁻¹ : ℂ) := by simp
  rw [hN]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_nonneg (by positivity)
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hPos (X j i)))

end EllipticLaw.Section4
