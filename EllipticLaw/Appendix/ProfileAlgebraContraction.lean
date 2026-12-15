module

public import EllipticLaw.Basic

/-! # A quantitative contraction argument for finite profile Dyson equations -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedRing E] [NormedSpace ℝ E]

theorem stochastic_profile_norm_bound {S : Profile ι} (hS : SymmetricStochastic S)
    (f : ι → E) {D : ℝ} (hD : 0 ≤ D) (hf : ∀ j, ‖f j‖ ≤ D) (i : ι) :
    ‖∑ j, S i j • f j‖ ≤ D := by
  calc
    _ ≤ ∑ j, ‖S i j • f j‖ := norm_sum_le _ _
    _ = ∑ j, S i j*‖f j‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hS.nonneg i j)]
    _ ≤ ∑ j, S i j*D := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hf j) (hS.nonneg i j))
    _ = _ := by rw [← Finset.sum_mul,hS.row_sum,one_mul]

theorem finite_algebra_dyson_contraction (m : ι → E) (M A : E)
    (hMA : M*A=1) (g : ι → E) {L C δ : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hM : ‖M‖ ≤ L) (hm : ∀ i, ‖m i‖ ≤ L)
    (hg : ∀ i, ‖g i‖ ≤ C*‖fun j => m j-M‖)
    (herr : ∀ i, ‖(A-g i)*m i-1‖ ≤ δ) (hq : C*L^2 < 1) :
    ∀ i, ‖m i-M‖ ≤ L*δ/(1-C*L^2) := by
  let D := ‖fun j => m j-M‖
  have hD : 0 ≤ D := norm_nonneg _
  have hpoint (i : ι) : ‖m i-M‖ ≤ L*δ+C*L^2*D := by
    have he : m i-M = M*((A-g i)*m i-1)+M*g i*m i := by
      calc
        _ = (M*A)*m i-M := by rw [hMA,one_mul]
        _ = _ := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖M*((A-g i)*m i-1)‖+‖M*g i*m i‖ := norm_add_le _ _
      _ ≤ ‖M‖*‖(A-g i)*m i-1‖+‖M‖*‖g i‖*‖m i‖ := by
        exact add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      _ ≤ L*δ+L*(C*D)*L := by gcongr <;> first | exact hM | exact hm i | exact hg i | exact herr i
      _ = _ := by ring
  have hDb : D ≤ L*δ+C*L^2*D := by
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hpoint
  have hden : 0 < 1-C*L^2 := by linarith
  have hfinal : D ≤ L*δ/(1-C*L^2) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  intro i
  exact (norm_le_pi_norm (fun j => m j-M) i).trans hfinal

theorem finite_profile_dyson_contraction {S : Profile ι} (hS : SymmetricStochastic S)
    (m : ι → E) (M A : E) (hMA : M*A=1) (Γ : E → E)
    {L C δ : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hM : ‖M‖ ≤ L) (hm : ∀ i, ‖m i‖ ≤ L)
    (hΓ : ∀ x, ‖Γ x‖ ≤ C*‖x‖)
    (herr : ∀ i, ‖(A-(∑ j, S i j • Γ (m j-M)))*m i-1‖ ≤ δ)
    (hq : C*L^2 < 1) : ∀ i, ‖m i-M‖ ≤ L*δ/(1-C*L^2) := by
  apply finite_algebra_dyson_contraction m M A hMA (fun i => ∑ j, S i j • Γ (m j-M))
    hL hC hδ hM hm _ herr hq
  intro i
  apply stochastic_profile_norm_bound hS _ (mul_nonneg hC (norm_nonneg _)) _ i
  intro j
  exact (hΓ _).trans (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (fun k => m k-M) j) hC)

end EllipticLaw
