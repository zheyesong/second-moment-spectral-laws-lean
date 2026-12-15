module

public import EllipticLaw.Appendix.FiniteDimensionalLift
public import EllipticLaw.Appendix.PairProductMatrix

/-! # Bounded representatives of real projected pair products -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.projectedProductMap (P : PairLaw) : ℂ →ₗ[ℝ] ((Fin P.dim × Fin P.dim) → ℝ) where
  toFun β := fun ij => (β*P.productMatrix ij.1 ij.2).re
  map_add' β γ := by funext ij; simp [add_mul,Complex.add_re]
  map_smul' r β := by
    funext ij
    simp only [RingHom.id_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.mul_im,zero_add]
    ring

def PairLaw.projectedProductEnergy (P : PairLaw) (β : ℂ) : ℝ :=
  ∑ i, ∑ j, ((β*P.productMatrix i j).re)^2

theorem PairLaw.projectedProductEnergy_nonneg (P : PairLaw) (β : ℂ) :
    0 ≤ P.projectedProductEnergy β := by unfold projectedProductEnergy; positivity

theorem PairLaw.projectedProduct_bounded_lift (P : PairLaw) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℂ, ∃ γ : ℂ,
      P.projectedProductMap γ = P.projectedProductMap β ∧
      ‖γ‖^2 ≤ K*P.projectedProductEnergy β := by
  obtain ⟨C,hC,hLift⟩ := finiteDimensional_range_lift_bound P.projectedProductMap
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro β
  obtain ⟨γ,hγ,hbound⟩ := hLift (P.projectedProductMap β) ⟨β,rfl⟩
  refine ⟨γ,hγ,?_⟩
  calc
    ‖γ‖^2 ≤ C^2*‖P.projectedProductMap β‖^2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg γ) hbound 2
    _ ≤ C^2*(∑ ij, (P.projectedProductMap β ij)^2) :=
      mul_le_mul_of_nonneg_left (finite_real_norm_square_le_sum _) (sq_nonneg C)
    _ = C^2*P.projectedProductEnergy β := by
      simp only [Fintype.sum_prod_type,projectedProductEnergy,projectedProductMap,LinearMap.coe_mk,AddHom.coe_mk]

theorem PairLaw.projectedProduct_value (P : PairLaw) (β : ℂ) (x : Coordinates P.dim) :
    (β*(P.U x*P.V x)).re = ∑ i, ∑ j, (β*P.productMatrix i j).re*x i*x j := by
  rw [← P.productMatrix_quadratic x]
  have he : β*coordinateBilinearForm P.productMatrix x x =
      coordinateBilinearForm (fun i j => β*P.productMatrix i j) x x := by
    simp only [coordinateBilinearForm,Finset.mul_sum,mul_assoc]
  change (β*coordinateBilinearForm P.productMatrix x x).re = _
  rw [he]
  simp only [coordinateBilinearForm,Complex.re_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

theorem PairLaw.projectedProduct_value_eq (P : PairLaw) {β γ : ℂ}
    (h : P.projectedProductMap γ = P.projectedProductMap β) (x : Coordinates P.dim) :
    (γ*(P.U x*P.V x)).re = (β*(P.U x*P.V x)).re := by
  rw [P.projectedProduct_value γ x,P.projectedProduct_value β x]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun h (i,j)
  change (γ*P.productMatrix i j).re = (β*P.productMatrix i j).re at he
  rw [he]

theorem PairLaw.projectedProduct_mean (P : PairLaw) (β : ℂ) :
    (β*P.tau).re = ∫ x, (β*(P.U x*P.V x)).re ∂P.law := by
  have hi := P.integrable_UV.const_mul β
  have hh := (integral_re hi).symm
  simpa only [RCLike.re_eq_complex_re,integral_const_mul,PairLaw.tau] using! hh

theorem PairLaw.projectedCenteredProduct_value_eq (P : PairLaw) {β γ : ℂ}
    (h : P.projectedProductMap γ = P.projectedProductMap β) (x : Coordinates P.dim) :
    (γ*(P.U x*P.V x-P.tau)).re = (β*(P.U x*P.V x-P.tau)).re := by
  have hm : (γ*P.tau).re = (β*P.tau).re := by
    rw [P.projectedProduct_mean γ,P.projectedProduct_mean β]
    exact integral_congr_ae (ae_of_all _ fun x => P.projectedProduct_value_eq h x)
  simp only [mul_sub,Complex.sub_re]
  rw [P.projectedProduct_value_eq h x,hm]

end EllipticLaw
