module

public import EllipticLaw.Appendix.PairAffineQuadraticNull
public import EllipticLaw.Appendix.MeanSquareMoments

/-! # Appendix A.3: the one-pair coefficient form is square-integrable and nondegenerate -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def pairSingleBlock (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β : ℂ) (x : Coordinates P.dim) : ℂ :=
  L x + β * (P.U x * P.V x - P.tau)

theorem PairLaw.linear_mean_zero (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) :
    (∫ x, L x ∂P.law) = 0 := by
  have h := L.toContinuousLinearMap.integral_comp_comm (P.memLp_coordinates.integrable (by norm_num))
  rw [P.centered_coordinates, map_zero] at h
  exact h

theorem pairSingleBlock_memLp (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β : ℂ) :
    MemLp (pairSingleBlock P L β) 2 P.law := by
  have h := (P.memLp_coordinates.continuousLinearMap_comp L.toContinuousLinearMap).add
    (P.memLp_centeredProduct.const_mul β)
  exact h

theorem pairSingleBlock_continuous (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β : ℂ) :
    Continuous (pairSingleBlock P L β) :=
  L.continuous_of_finiteDimensional.add (continuous_const.mul (P.product_continuous.sub continuous_const))

theorem pairSingleBlock_mean_zero (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β : ℂ) :
    (∫ x, pairSingleBlock P L β x ∂P.law) = 0 := by
  have hL : Integrable L P.law :=
    (P.memLp_coordinates.continuousLinearMap_comp L.toContinuousLinearMap).integrable (by norm_num)
  have hQ : Integrable (fun x => β * (P.U x * P.V x - P.tau)) P.law :=
    (P.memLp_centeredProduct.const_mul β).integrable (by norm_num)
  unfold pairSingleBlock
  rw [integral_add hL hQ, integral_const_mul, P.linear_mean_zero L,
    P.centeredProduct_mean, mul_zero, add_zero]

theorem pairSingleBlock_zeroSet_null (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β : ℂ)
    (hne : β ≠ 0 ∨ L ≠ 0) : P.law {x | pairSingleBlock P L β x = 0} = 0 := by
  have h := P.affineQuadratic_zeroSet_null L β (-(β * P.tau)) (hne.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have he : {x | pairSingleBlock P L β x = 0} = {x | β * (P.U x * P.V x) + L x + -(β * P.tau) = 0} := by
    ext x
    have hq : pairSingleBlock P L β x = β * (P.U x * P.V x) + L x + -(β * P.tau) := by
      unfold pairSingleBlock
      ring
    simp only [Set.mem_ofPred_eq, hq]
  rw [he]
  exact h

theorem pairSingleBlock_variance_pos (P : PairLaw) (L : Coordinates P.dim →ₗ[ℝ] ℂ) (β : ℂ)
    (hne : β ≠ 0 ∨ L ≠ 0) : 0 < ∫ x, ‖pairSingleBlock P L β x‖ ^ 2 ∂P.law := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    (memLp_norm_square_integrable (pairSingleBlock_memLp P L β))).mpr
  have hs : Function.support (fun x => ‖pairSingleBlock P L β x‖ ^ 2) = {x | pairSingleBlock P L β x = 0}ᶜ := by
    ext x
    simp [Function.support, norm_eq_zero]
  have hz := pairSingleBlock_zeroSet_null P L β hne
  have hm : MeasurableSet {x | pairSingleBlock P L β x = 0} :=
    measurableSet_eq_fun (pairSingleBlock_continuous P L β).measurable measurable_const
  rw [hs, measure_compl hm (by rw [hz]; exact ENNReal.zero_ne_top), hz]
  simp

end EllipticLaw
