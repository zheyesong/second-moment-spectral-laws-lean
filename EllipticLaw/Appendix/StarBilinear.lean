module

public import EllipticLaw.Appendix.StarMultilinear

/-! # Appendix A.3: the determinant is affine in the diagonal and bilinear in the off-diagonal star -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

set_option backward.isDefEq.respectTransparency false

theorem determinant_star_bilinear_expansion (A : Matrix ι ι R) (a : ι) :
    A.det = A a a * starBilinearCoefficient A a a a +
      ∑ j ∈ Finset.univ.erase a, ∑ k ∈ Finset.univ.erase a,
        A a j * A k a * starBilinearCoefficient A a j k := by
  let f (j k : ι) := A a j * (if k = a then (if j = a then 1 else 0) else A k a) * starBilinearCoefficient A a j k
  have hdiag : (∑ k, f a k) = A a a * starBilinearCoefficient A a a a := by
    rw [Finset.sum_eq_single a]
    · simp [f]
    · intro k _ hk
      simp only [f, ite_eq_right hk, starBilinearCoefficient_diag_off_zero A a k hk, mul_zero]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  have hoff (j : ι) (hj : j ≠ a) : (∑ k, f j k) =
      ∑ k ∈ Finset.univ.erase a, A a j * A k a * starBilinearCoefficient A a j k := by
    rw [← Finset.sum_erase_add Finset.univ (fun k => f j k) (Finset.mem_univ a)]
    have hz : f j a = 0 := by simp [f, hj]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [f, ite_eq_right (Finset.mem_erase.mp hk).1]
  rw [determinant_star_double_expansion A a]
  change (∑ j, ∑ k, f j k) = _
  rw [← Finset.add_sum_erase Finset.univ (fun j => ∑ k, f j k) (Finset.mem_univ a), hdiag]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact hoff j (Finset.mem_erase.mp hj).1

theorem determinant_star_bilinear_expansion_fixed_outside (A B : Matrix ι ι R) (a : ι)
    (hAB : ∀ i j, i ≠ a → j ≠ a → A i j = B i j) :
    A.det = A a a * starBilinearCoefficient B a a a +
      ∑ j ∈ Finset.univ.erase a, ∑ k ∈ Finset.univ.erase a,
        A a j * A k a * starBilinearCoefficient B a j k := by
  rw [determinant_star_bilinear_expansion A a]
  simp only [starBilinearCoefficient_offStar_congr A B a _ _ hAB]

end EllipticLaw
