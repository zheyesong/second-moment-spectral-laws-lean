module

public import EllipticLaw.Section4.HermitizedFockDyson
public import EllipticLaw.Section4.HermitizedScalarSystem

/-! # From the Hermitized matrix equation to its real vector equations -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitizedLeftImaginary (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) (i : ι) : ℝ :=
  (M (Sum.inl i) (Sum.inl i)).im

def hermitizedRightImaginary (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) (i : ι) : ℝ :=
  (M (Sum.inr i) (Sum.inr i)).im

theorem complex_eq_I_im_of_re_zero (z : ℂ) (hz : z.re = 0) : z = Complex.I * z.im := by
  apply Complex.ext <;> simp [hz]

def hermitizedRealCoefficient (d : ι → ℂ) (g l : ι → ℝ) :
    Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal (fun i => -(Complex.I * g i))) (Matrix.diagonal d)
    (Matrix.diagonal (fun i => star (d i))) (Matrix.diagonal (fun i => -(Complex.I * l i)))

theorem hermitized_dyson_coefficient_real (S : ι → ι → ℝ) (d : ι → ℂ) (η : ℝ)
    (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ)
    (hpure : ∀ u, (M u u).re = 0) :
    hermitizedDiagonalField d - (Complex.I * η) • 1 - hermitizedProfileSelfEnergy S M =
      hermitizedRealCoefficient d (dysonG S (hermitizedRightImaginary M) η)
        (dysonL S (hermitizedLeftImaginary M) η) := by
  have hdiag (u) : M u u = Complex.I * (M u u).im := complex_eq_I_im_of_re_zero _ (hpure u)
  have hrow (i : ι) : (∑ j, (S i j : ℂ) * M (Sum.inr j) (Sum.inr j)) =
      Complex.I * (∑ j, S i j * hermitizedRightImaginary M j : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdiag]
    change _ = Complex.I * ((S i j : ℂ) * (M (Sum.inr j) (Sum.inr j)).im)
    ring
  have hcol (i : ι) : (∑ j, (S j i : ℂ) * M (Sum.inl j) (Sum.inl j)) =
      Complex.I * (∑ j, S j i * hermitizedLeftImaginary M j : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdiag]
    change _ = Complex.I * ((S j i : ℂ) * (M (Sum.inl j) (Sum.inl j)).im)
    ring
  ext u v
  cases u <;> cases v <;>
    simp [hermitizedDiagonalField, hermitizedProfileSelfEnergy, hermitizedRealCoefficient,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.conjTranspose_apply, hrow, hcol, dysonG, dysonL,
      Complex.ofReal_add, eq_comm] <;>
    split_ifs <;> ring

theorem hermitizedRealCoefficient_mul_left (d : ι → ℂ) (g l : ι → ℝ)
    (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) (i : ι) (v : HermitizedSite ι) :
    (hermitizedRealCoefficient d g l * M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) (Sum.inl i) v =
      (-(Complex.I * g i)) * M (Sum.inl i) v + d i * M (Sum.inr i) v := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, hermitizedRealCoefficient, Matrix.diagonal_apply,
    ite_mul, Finset.sum_ite_eq, eq_comm]

theorem hermitizedRealCoefficient_mul_right (d : ι → ℂ) (g l : ι → ℝ)
    (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) (i : ι) (v : HermitizedSite ι) :
    (hermitizedRealCoefficient d g l * M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ) (Sum.inr i) v =
      star (d i) * M (Sum.inl i) v + (-(Complex.I * l i)) * M (Sum.inr i) v := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, hermitizedRealCoefficient, Matrix.diagonal_apply,
    ite_mul, Finset.sum_ite_eq, eq_comm]

end EllipticLaw.Section4
