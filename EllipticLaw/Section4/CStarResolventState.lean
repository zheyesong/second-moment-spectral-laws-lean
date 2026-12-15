module

public import EllipticLaw.Section4.CStarStateStrictPositive
public import EllipticLaw.Section4.FockPencilResolvent

/-! # Strictly positive imaginary part of a traced self-adjoint resolvent -/

@[expose] public section
noncomputable section
open scoped ComplexOrder

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

theorem positive_state_resolvent_im_pos (φ : A →P[ℂ] ℂ) (hOne : φ 1 = 1)
    (X : A) (hX : IsSelfAdjoint X) {η : ℝ} (hη : 0 < η) :
    0 < (φ (Ring.inverse (X - algebraMap ℂ A (Complex.I * η)))).im := by
  let q : ℂ := Complex.I * η
  let U : A := X - algebraMap ℂ A q
  let R : A := Ring.inverse U
  have hUnit : IsUnit U := isUnit_selfAdjoint_sub_nonreal X hX (by simpa [q] using hη.ne')
  have hUR : U * R = 1 := Ring.mul_inverse_cancel U hUnit
  have hRU : R * U = 1 := Ring.inverse_mul_cancel U hUnit
  have hRUnit : IsUnit R := by
    dsimp only [R]
    rw [Ring.inverse_of_isUnit hUnit]
    exact (hUnit.unit⁻¹).isUnit
  have hStar : star R * star U = 1 := by rw [← star_mul, hUR, star_one]
  have hScalar : star U - U = (2 * q) • (1 : A) := by
    dsimp only [U]
    rw [star_sub, hX.star_eq, ← algebraMap_star_comm]
    have hq : star q = -q := by simp [q, Complex.star_def]
    rw [hq, map_neg, Algebra.algebraMap_eq_smul_one]
    calc
      _ = q • (1 : A) + q • 1 := by abel
      _ = (q + q) • (1 : A) := (add_smul q q 1).symm
      _ = _ := by congr 1; ring
  have hDiff : R - star R = (2 * q) • (star R * R) := by
    calc
      _ = star R * star U * R - star R * U * R := by
        rw [hStar, one_mul, mul_assoc (star R) U R, hUR, mul_one]
      _ = star R * (star U - U) * R := by noncomm_ring
      _ = star R * ((2*q) • (1 : A)) * R := by rw [hScalar]
      _ = _ := by rw [mul_smul_comm, mul_one, smul_mul_assoc]
  have hQ : IsStrictlyPositive (star R * R) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨star_mul_self_nonneg R, hRUnit.star.mul hRUnit⟩
  have hPos := normalized_positive_state_strictlyPositive_re_pos φ hOne hQ
  have hMap := congrArg φ hDiff
  rw [map_sub, map_star, map_smul, smul_eq_mul] at hMap
  have hIm := congrArg Complex.im hMap
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
    Complex.mul_re, q, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add,
    add_zero, one_mul] at hIm
  norm_num at hIm
  change 0 < (φ R).im
  nlinarith

end EllipticLaw.Section4
