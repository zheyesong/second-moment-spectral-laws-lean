module

public import EllipticLaw.Appendix.StarPolynomialSpace

/-! # Appendix A.3: linear terms, within-pair quadratics, and cross-pair products span the star -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

theorem restrictedStar_diagonal_linear_mem (L : Coordinates D.dim →ₗ[ℝ] ℂ) :
    (fun ω : StarCoordinates P D ι => L ω.1) ∈ restrictedStarSpace P D := by
  have he : (fun ω : StarCoordinates P D ι => L ω.1) =
      (fun ω => ∑ i, linearCoordinateCoefficients L i * (ω.1 i : ℂ)) := by
    funext ω
    exact linear_eq_coordinateLinearForm L ω.1
  rw [he]
  apply restrictedStar_sum_mem P D Finset.univ
  intro i _
  exact restrictedStar_smul_mem P D _ (starFeature_mem P D (.diagonal i))

theorem restrictedStar_pair_linear_mem (L : Coordinates P.dim →ₗ[ℝ] ℂ) (j : ι) :
    (fun ω : StarCoordinates P D ι => L (ω.2 j)) ∈ restrictedStarSpace P D := by
  have he : (fun ω : StarCoordinates P D ι => L (ω.2 j)) =
      (fun ω => ∑ i, linearCoordinateCoefficients L i * (ω.2 j i : ℂ)) := by
    funext ω
    exact linear_eq_coordinateLinearForm L (ω.2 j)
  rw [he]
  apply restrictedStar_sum_mem P D Finset.univ
  intro i _
  exact restrictedStar_smul_mem P D _ (starFeature_mem P D (.linear j i))

theorem restrictedStar_within_product_mem (j : ι) :
    (fun ω : StarCoordinates P D ι => P.U (ω.2 j) * P.V (ω.2 j)) ∈ restrictedStarSpace P D := by
  have h := restrictedStar_add_mem P D (starFeature_mem P D (.within j)) (restrictedStar_constant_mem P D P.tau)
  have he : (fun ω : StarCoordinates P D ι => P.U (ω.2 j) * P.V (ω.2 j)) =
      (fun ω => starFeatureValue P D (.within j) ω + P.tau) := by
    funext ω
    simp [starFeatureValue]
  rw [he]
  exact h

theorem restrictedStar_cross_coordinate_mem {j k : ι} (hjk : j ≠ k) (i l : Fin P.dim) :
    (fun ω : StarCoordinates P D ι => (ω.2 j i : ℂ) * (ω.2 k l : ℂ)) ∈ restrictedStarSpace P D := by
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact starFeature_mem P D (.cross ⟨(j, k), hjk⟩ i l)
  · have h := starFeature_mem P D (.cross ⟨(k, j), hkj⟩ l i)
    have he : starFeatureValue P D (.cross ⟨(k, j), hkj⟩ l i) =
        (fun ω : StarCoordinates P D ι => (ω.2 j i : ℂ) * (ω.2 k l : ℂ)) := by
      funext ω
      simp only [starFeatureValue, mul_comm]
    rw [he] at h
    exact h

theorem restrictedStar_cross_linear_product_mem {j k : ι} (hjk : j ≠ k)
    (L K : Coordinates P.dim →ₗ[ℝ] ℂ) :
    (fun ω : StarCoordinates P D ι => L (ω.2 j) * K (ω.2 k)) ∈ restrictedStarSpace P D := by
  have he : (fun ω : StarCoordinates P D ι => L (ω.2 j) * K (ω.2 k)) =
      (fun ω => ∑ i, ∑ l, (linearCoordinateCoefficients L i * linearCoordinateCoefficients K l) *
        ((ω.2 j i : ℂ) * (ω.2 k l : ℂ))) := by
    funext ω
    rw [linear_eq_coordinateLinearForm L (ω.2 j), linear_eq_coordinateLinearForm K (ω.2 k)]
    unfold coordinateLinearForm
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he]
  apply restrictedStar_sum_mem P D Finset.univ
  intro i _
  apply restrictedStar_sum_mem P D Finset.univ
  intro l _
  exact restrictedStar_smul_mem P D _ (restrictedStar_cross_coordinate_mem P D hjk i l)

theorem restrictedStar_pair_product_mem (j k : ι) :
    (fun ω : StarCoordinates P D ι => P.U (ω.2 j) * P.V (ω.2 k)) ∈ restrictedStarSpace P D := by
  by_cases hjk : j = k
  · subst k
    exact restrictedStar_within_product_mem P D j
  · exact restrictedStar_cross_linear_product_mem P D hjk P.U P.V

theorem restrictedStar_affine_pair_product_mem (j k : ι) (r0 r1 c0 c1 : ℂ) :
    (fun ω : StarCoordinates P D ι =>
      (r0 + r1 * P.U (ω.2 j)) * (c0 + c1 * P.V (ω.2 k))) ∈ restrictedStarSpace P D := by
  have h0 := restrictedStar_constant_mem P D (ι := ι) (r0 * c0)
  have h1 := restrictedStar_smul_mem P D (r1 * c0) (restrictedStar_pair_linear_mem P D P.U j)
  have h2 := restrictedStar_smul_mem P D (r0 * c1) (restrictedStar_pair_linear_mem P D P.V k)
  have h3 := restrictedStar_smul_mem P D (r1 * c1) (restrictedStar_pair_product_mem P D j k)
  have h := restrictedStar_add_mem P D (restrictedStar_add_mem P D (restrictedStar_add_mem P D h0 h1) h2) h3
  have he : (fun ω : StarCoordinates P D ι =>
      (r0 + r1 * P.U (ω.2 j)) * (c0 + c1 * P.V (ω.2 k))) =
      (fun ω => ((r0 * c0 + (r1 * c0) * P.U (ω.2 j)) + (r0 * c1) * P.V (ω.2 k)) +
        (r1 * c1) * (P.U (ω.2 j) * P.V (ω.2 k))) := by
    funext ω
    ring
  rw [he]
  exact h

end EllipticLaw
