module

public import EllipticLaw.Section5.RegularizedSquaredModulusMoments
public import EllipticLaw.Section4.FockPositiveStates
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! # Uniform scalar approximation controls normalized continuous-functional-calculus traces -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem cfc_trace_difference_bound (τ : A →L[ℂ] ℂ) (hτ : ‖τ‖ ≤ 1)
    (X : A) (hX : IsSelfAdjoint X) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ X)) (hg : ContinuousOn g (spectrum ℝ X))
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x ∈ spectrum ℝ X, |f x - g x| ≤ δ) :
    |(τ (cfc f X)).re - (τ (cfc g X)).re| ≤ δ := by
  have hCFC : ‖cfc (fun x => f x - g x) X‖ ≤ δ := by
    apply norm_cfc_le hδ
    simpa only [Real.norm_eq_abs] using hfg
  calc
    _ = |(τ (cfc (fun x => f x - g x) X)).re| := by
      rw [cfc_sub f g X hf hg, map_sub, Complex.sub_re]
    _ ≤ ‖τ (cfc (fun x => f x - g x) X)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖τ‖ * ‖cfc (fun x => f x - g x) X‖ := τ.le_opNorm _
    _ ≤ 1 * δ := mul_le_mul hτ hCFC (norm_nonneg _) zero_le_one
    _ = δ := one_mul _

theorem cfc_trace_polynomial_sum (τ : A →L[ℂ] ℂ) (X : A) (hX : IsSelfAdjoint X)
    (p : Polynomial ℝ) :
    (τ (cfc p.eval X)).re =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (τ (X ^ k)).re := by
  rw [cfc_polynomial p X hX, Polynomial.aeval_eq_sum_range, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hReal : τ ((p.coeff k) • X ^ k) = (p.coeff k) • τ (X ^ k) :=
    τ.map_smul_of_tower (p.coeff k) (X ^ k)
  rw [hReal]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

end EllipticLaw.Section5
