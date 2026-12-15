module

public import EllipticLaw.Appendix.StarFeatureSpan

/-! # Appendix A.3: a complete restricted-star representation from the matrix entries -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem determinant_mem_restrictedStarSpace
    (A : StarCoordinates P D ι → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (a : ι)
    (d0 : ℂ) (L0 : Coordinates D.dim →ₗ[ℝ] ℂ) (r0 r1 c0 c1 : ι → ℂ)
    (hdiag : ∀ ω, A ω a a = d0 + L0 ω.1)
    (hrow : ∀ j, j ≠ a → ∀ ω, A ω a j = r0 j + r1 j * P.U (ω.2 j))
    (hcol : ∀ k, k ≠ a → ∀ ω, A ω k a = c0 k + c1 k * P.V (ω.2 k))
    (houtside : ∀ ω i j, i ≠ a → j ≠ a → A ω i j = B i j) :
    (fun ω => (A ω).det) ∈ restrictedStarSpace P D := by
  have he : (fun ω => (A ω).det) = (fun ω =>
      starBilinearCoefficient B a a a * (d0 + L0 ω.1) +
      ∑ j ∈ Finset.univ.erase a, ∑ k ∈ Finset.univ.erase a,
        starBilinearCoefficient B a j k *
          ((r0 j + r1 j * P.U (ω.2 j)) * (c0 k + c1 k * P.V (ω.2 k)))) := by
    funext ω
    rw [determinant_star_bilinear_expansion_fixed_outside (A ω) B a (houtside ω), hdiag ω]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrow j (Finset.mem_erase.mp hj).1 ω, hcol k (Finset.mem_erase.mp hk).1 ω]
      ring
  rw [he]
  apply restrictedStar_add_mem P D
  · exact restrictedStar_smul_mem P D _ (restrictedStar_add_mem P D
      (restrictedStar_constant_mem P D (ι := ι) d0) (restrictedStar_diagonal_linear_mem P D (ι := ι) L0))
  · apply restrictedStar_sum_mem P D (Finset.univ.erase a)
    intro j _
    apply restrictedStar_sum_mem P D (Finset.univ.erase a)
    intro k _
    exact restrictedStar_smul_mem P D _ (restrictedStar_affine_pair_product_mem P D j k (r0 j) (r1 j) (c0 k) (c1 k))

theorem determinant_restrictedStar_representation
    (A : StarCoordinates P D ι → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) (a : ι)
    (d0 : ℂ) (L0 : Coordinates D.dim →ₗ[ℝ] ℂ) (r0 r1 c0 c1 : ι → ℂ)
    (hdiag : ∀ ω, A ω a a = d0 + L0 ω.1)
    (hrow : ∀ j, j ≠ a → ∀ ω, A ω a j = r0 j + r1 j * P.U (ω.2 j))
    (hcol : ∀ k, k ≠ a → ∀ ω, A ω k a = c0 k + c1 k * P.V (ω.2 k))
    (houtside : ∀ ω i j, i ≠ a → j ≠ a → A ω i j = B i j) :
    ∃ c : StarFeatureIndex ι P.dim D.dim → ℂ, ∀ ω, (A ω).det = starPolynomialEval P D c ω :=
  restrictedStarSpace_representation P D (determinant_mem_restrictedStarSpace P D A B a d0 L0 r0 r1 c0 c1 hdiag hrow hcol houtside)

end EllipticLaw
