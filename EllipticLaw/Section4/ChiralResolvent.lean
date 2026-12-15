module

public import EllipticLaw.Section4.FockPencilResolvent

/-! # The adjoint symmetry of an actual chiral self-adjoint resolvent -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A : Type*} [CStarAlgebra A]

theorem chiral_resolvent_adjoint (X J : A) (hX : IsSelfAdjoint X)
    (hJ : J * J = 1) (hAnti : J * X * J = -X) {η : ℝ} (hη : 0 < η) :
    J * Ring.inverse (X - algebraMap ℂ A (Complex.I * η)) * J =
      -star (Ring.inverse (X - algebraMap ℂ A (Complex.I * η))) := by
  let q : ℂ := Complex.I * η
  let U : A := X - algebraMap ℂ A q
  let R : A := Ring.inverse U
  have hUnit : IsUnit U := isUnit_selfAdjoint_sub_nonreal X hX (by simpa [q] using hη.ne')
  have hUR : U * R = 1 := Ring.mul_inverse_cancel U hUnit
  have hStarR : star R * star U = 1 := by rw [← star_mul, hUR, star_one]
  have hStarU : star U = X + algebraMap ℂ A q := by
    dsimp only [U]
    rw [star_sub, hX.star_eq, ← algebraMap_star_comm]
    have hq : star q = -q := by simp [q, Complex.star_def]
    rw [hq, map_neg, sub_neg_eq_add]
  have hJAJ : J * U * J = -star U := by
    calc
      _ = J * X * J - J * algebraMap ℂ A q * J := by dsimp only [U]; noncomm_ring
      _ = -X - q • (J * J) := by
        rw [hAnti, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      _ = -(X + algebraMap ℂ A q) := by rw [hJ, Algebra.algebraMap_eq_smul_one]; abel
      _ = _ := by rw [hStarU]
  have hTemp : (J * U * J) * (J * R * J) = 1 := by
    calc
      _ = J * U * (J * J) * R * J := by noncomm_ring
      _ = J * (U * R) * J := by rw [hJ]; noncomm_ring
      _ = 1 := by rw [hUR, mul_one, hJ]
  have hLeft : star U * (-(J * R * J)) = 1 := by
    rw [hJAJ] at hTemp
    simpa only [neg_mul, mul_neg] using hTemp
  have hEq : -(J * R * J) = star R := by
    calc
      _ = (star R * star U) * (-(J * R * J)) := by rw [hStarR, one_mul]
      _ = star R * (star U * (-(J * R * J))) := by rw [mul_assoc]
      _ = star R := by rw [hLeft, mul_one]
  exact neg_eq_iff_eq_neg.mp hEq

end EllipticLaw.Section4
