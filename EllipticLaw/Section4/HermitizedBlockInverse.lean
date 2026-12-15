module

public import EllipticLaw.Section4.CStarBlockMatrices
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # The diagonal blocks of the actual Hermitized inverse -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A]
  [Algebra ℂ A] [StarModule ℂ A]

def cstarHermitization (Y : CStarMatrix ι ι A) : CStarMatrix (Sum ι ι) (Sum ι ι) A :=
  cstarFromBlocks 0 Y (star Y) 0

theorem cstarHermitization_selfAdjoint (Y : CStarMatrix ι ι A) :
    star (cstarHermitization Y) = cstarHermitization Y := by
  simp only [cstarHermitization, cstarFromBlocks_star, star_zero, star_star]

theorem cstarHermitization_shift (Y : CStarMatrix ι ι A) (q : ℂ) :
    cstarHermitization Y - algebraMap ℂ (CStarMatrix (Sum ι ι) (Sum ι ι) A) q =
      cstarFromBlocks (-algebraMap ℂ (CStarMatrix ι ι A) q) Y (star Y)
        (-algebraMap ℂ (CStarMatrix ι ι A) q) := by
  apply CStarMatrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [cstarHermitization, cstarFromBlocks, CStarMatrix.algebraMap_apply]

theorem cstarHermitization_shift_product (Y : CStarMatrix ι ι A) (η : ℝ) :
    (cstarHermitization Y - algebraMap ℂ _ (Complex.I * η)) *
      (cstarHermitization Y + algebraMap ℂ _ (Complex.I * η)) =
        cstarFromBlocks (Y * star Y + (η^2) • 1) 0 0 (star Y * Y + (η^2) • 1) := by
  let q : CStarMatrix ι ι A := algebraMap ℂ _ (Complex.I * η)
  have hq : q * q = -((η^2) • (1 : CStarMatrix ι ι A)) := by
    dsimp only [q]
    rw [← map_mul]
    have h : (Complex.I * (η : ℂ)) * (Complex.I * η) = -((η^2 : ℝ) : ℂ) := by
      calc
        _ = (Complex.I * Complex.I) * (η : ℂ)^2 := by ring
        _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
    rw [h, map_neg, Algebra.algebraMap_eq_smul_one]
    rfl
  have hPlus : cstarHermitization Y + algebraMap ℂ (CStarMatrix (Sum ι ι) (Sum ι ι) A) (Complex.I * η) =
      cstarFromBlocks q Y (star Y) q := by
    rw [← cstarFromBlocks_scalar (ι := ι) (A := A) (Complex.I * η),
      cstarHermitization, cstarFromBlocks_add]
    simp only [zero_add, add_zero]
    rfl
  rw [cstarHermitization_shift, hPlus, cstarFromBlocks_mul]
  change cstarFromBlocks (-q * q + Y * star Y) (-q * Y + Y * q)
    (star Y * q + -q * star Y) (star Y * Y + -q * q) = _
  have hqY : q * Y = Y * q := Algebra.commutes (Complex.I * (η : ℂ)) Y
  have hqStarY : q * star Y = star Y * q := Algebra.commutes (Complex.I * (η : ℂ)) (star Y)
  simp only [neg_mul, hq, neg_neg, hqY, hqStarY, neg_add_cancel, add_neg_cancel, add_comm]

/-- This is an identity of actual ring inverses, with genuine invertibility
assumptions. No formal resolvent or vector solution is substituted. -/
theorem cstarHermitization_inverse_blocks (Y : CStarMatrix ι ι A) (η : ℝ)
    (hK : IsUnit (cstarHermitization Y - algebraMap ℂ _ (Complex.I * η)))
    (hQ : IsUnit (Y * star Y + (η^2) • 1))
    (hQ' : IsUnit (star Y * Y + (η^2) • 1)) :
    Ring.inverse (cstarHermitization Y - algebraMap ℂ _ (Complex.I * η)) =
      (cstarHermitization Y + algebraMap ℂ _ (Complex.I * η)) *
        cstarFromBlocks (Ring.inverse (Y * star Y + (η^2) • 1)) 0 0
          (Ring.inverse (star Y * Y + (η^2) • 1)) := by
  let K := cstarHermitization Y - algebraMap ℂ (CStarMatrix (Sum ι ι) (Sum ι ι) A) (Complex.I * η)
  let T := (cstarHermitization Y + algebraMap ℂ (CStarMatrix (Sum ι ι) (Sum ι ι) A) (Complex.I * η)) *
    cstarFromBlocks (Ring.inverse (Y * star Y + (η^2) • 1)) 0 0
      (Ring.inverse (star Y * Y + (η^2) • 1))
  have hKT : K * T = 1 := by
    dsimp only [K, T]
    rw [← mul_assoc, cstarHermitization_shift_product, cstarFromBlocks_mul]
    simp only [mul_zero, zero_mul, add_zero, zero_add, Ring.mul_inverse_cancel _ hQ,
      Ring.mul_inverse_cancel _ hQ', cstarFromBlocks_one]
  change Ring.inverse K = T
  calc
    _ = Ring.inverse K * (K * T) := by rw [hKT, mul_one]
    _ = T := by rw [← mul_assoc, Ring.inverse_mul_cancel K hK, one_mul]

theorem cstarHermitization_inverse_left_entry (Y : CStarMatrix ι ι A) (η : ℝ)
    (hK : IsUnit (cstarHermitization Y - algebraMap ℂ _ (Complex.I * η)))
    (hQ : IsUnit (Y * star Y + (η^2) • 1))
    (hQ' : IsUnit (star Y * Y + (η^2) • 1)) (i j : ι) :
    Ring.inverse (cstarHermitization Y - algebraMap ℂ _ (Complex.I * η)) (Sum.inl i) (Sum.inl j) =
      (Complex.I * η) • Ring.inverse (Y * star Y + (η^2) • 1) i j := by
  rw [cstarHermitization_inverse_blocks Y η hK hQ hQ']
  simp [CStarMatrix.mul_apply, Fintype.sum_sum_type, cstarHermitization, cstarFromBlocks,
    CStarMatrix.algebraMap_apply, CStarMatrix.one_apply, ite_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]

end EllipticLaw.Section4
