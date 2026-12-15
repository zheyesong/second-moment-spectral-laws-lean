module

public import EllipticLaw.Appendix.ReciprocalDysonBlocks

/-! # Large-height contraction for finite two-by-two profile Dyson equations -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stochastic_twoMatrix_profile_norm_bound {S : Profile ι} (hS : SymmetricStochastic S)
    (f : ι → Matrix (Fin 2) (Fin 2) ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ j, ‖f j‖ ≤ D) (i : ι) : ‖∑ j, (S i j:ℂ) • f j‖ ≤ D := by
  have he : (∑ j, (S i j:ℂ) • f j) = ∑ j, S i j • f j := by
    apply Finset.sum_congr rfl
    intro j hj
    ext a b
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [he]
  exact stochastic_profile_norm_bound hS f hD hf i

theorem finite_matrix_dyson_contraction {S : Profile ι} (hS : SymmetricStochastic S)
    (m : ι → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (z ξ τ : ℂ)
    (hτ : ‖τ‖ ≤ 1) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hM : ‖M‖ ≤ L) (hm : ∀ i, ‖m i‖ ≤ L)
    (hroot : M*(spectralShiftBlock z-ξ • 1-ellipticCovarianceMap τ M)=1)
    (herr : ∀ i, ‖((spectralShiftBlock z-ξ • 1)-
      (∑ j, (S i j:ℂ) • ellipticCovarianceMap τ (m j)))*m i-1‖ ≤ δ)
    (hq : 2*L^2 < 1) : ∀ i, ‖m i-M‖ ≤ L*δ/(1-2*L^2) := by
  let A := spectralShiftBlock z-ξ • 1-ellipticCovarianceMap τ M
  let g := fun i => ∑ j, (S i j:ℂ) • ellipticCovarianceMap τ (m j-M)
  have hsub (j : ι) : ellipticCovarianceMap τ (m j-M) =
      ellipticCovarianceMap τ (m j)-ellipticCovarianceMap τ M :=
    (ellipticCovarianceLinear τ).map_sub (m j) M
  have hsum (i : ι) : g i =
      (∑ j, (S i j:ℂ) • ellipticCovarianceMap τ (m j))-ellipticCovarianceMap τ M := by
    dsimp only [g]
    simp_rw [hsub,smul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_smul]
    have hs : (∑ j, (S i j:ℂ))=1 := by
      rw [← Complex.ofReal_sum,hS.row_sum,Complex.ofReal_one]
    rw [hs,one_smul]
  have hA (i : ι) : A-g i = spectralShiftBlock z-ξ • 1-
      (∑ j, (S i j:ℂ) • ellipticCovarianceMap τ (m j)) := by
    dsimp only [A]
    rw [hsum]
    abel
  apply finite_algebra_dyson_contraction m M A hroot g hL (by norm_num) hδ hM hm _ _ hq
  · intro i
    apply stochastic_twoMatrix_profile_norm_bound hS _ (by positivity) _ i
    intro j
    exact (ellipticCovarianceMap_norm_le hτ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun k => m k-M) j) (by norm_num))
  · intro i
    rw [hA]
    exact herr i

end EllipticLaw
