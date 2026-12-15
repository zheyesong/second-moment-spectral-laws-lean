module

public import EllipticLaw.Appendix.MatrixFrobeniusMoment
public import EllipticLaw.Appendix.TensorMoments

/-! # Frobenius squares as real traces -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem trace_mul_conjTranspose_eq_frobeniusSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : (A * Aᴴ).trace = (matrixFrobeniusSq A : ℂ) := by
  calc
    _ = ∑ i, ∑ j, A i j * conj (A i j) := rfl
    _ = ∑ i, ∑ j, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (norm_sq_as_mul_conj _).symm
    _ = _ := by simp only [matrixFrobeniusSq, Complex.ofReal_sum]

theorem frobeniusSq_eq_trace_mul_conjTranspose_re {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : matrixFrobeniusSq A = (A * Aᴴ).trace.re := by
  rw [trace_mul_conjTranspose_eq_frobeniusSq, Complex.ofReal_re]

end EllipticLaw
