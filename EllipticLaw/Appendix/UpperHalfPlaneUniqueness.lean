module

public import EllipticLaw.Appendix.HolomorphicNormalFamily
public import EllipticLaw.Appendix.VerticalNonrealApproximation
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The large imaginary axis is a uniqueness set in the upper half-plane -/

@[expose] public section
noncomputable section
open Set Filter Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def positiveImaginaryDomain : Set ℂ := {ξ | 0 < ξ.im}

def largeImaginaryAxis : Set ℂ := {ξ | ξ.re=0 ∧ 4 < ξ.im}

theorem positiveImaginaryDomain_isOpen : IsOpen positiveImaginaryDomain :=
  isOpen_lt continuous_const Complex.continuous_im

theorem positiveImaginaryDomain_isPreconnected : IsPreconnected positiveImaginaryDomain :=
  (convex_halfSpace_im_gt 0).isPreconnected

theorem largeImaginaryAxis_subset : largeImaginaryAxis ⊆ positiveImaginaryDomain := by
  intro ξ hξ
  exact lt_trans (by norm_num : (0:ℝ) < 4) hξ.2

theorem largeImaginaryAxis_analytic_uniqueness {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → E) (hf : DifferentiableOn ℂ f positiveImaginaryDomain)
    (hg : DifferentiableOn ℂ g positiveImaginaryDomain)
    (heq : ∀ ξ ∈ largeImaginaryAxis, f ξ=g ξ) : EqOn f g positiveImaginaryDomain := by
  let z0 : ℂ := 5*Complex.I
  have hz0 : z0 ∈ positiveImaginaryDomain := by norm_num [z0,positiveImaginaryDomain]
  have hz0re : z0.re=0 := by norm_num [z0]
  have hz0im : z0.im=5 := by norm_num [z0]
  have hseq (n : ℕ) : verticalApproximation z0 n ∈ {ξ | f ξ=g ξ} \ {z0} := by
    have hp : 0 < 1/((n:ℝ)+1) := by positivity
    have hre : (verticalApproximation z0 n).re=0 := by
      simp only [verticalApproximation,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,hz0re,mul_zero,zero_mul,zero_sub,add_zero,neg_zero,zero_add]
    have him : (verticalApproximation z0 n).im=5+1/((n:ℝ)+1) := by
      simp only [verticalApproximation,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,hz0im,mul_zero,zero_mul,mul_one,add_zero]
    have haxis : verticalApproximation z0 n ∈ largeImaginaryAxis := ⟨hre,by rw [him]; linarith⟩
    refine ⟨heq _ haxis, ?_⟩
    intro h
    have hh := congrArg Complex.im (Set.mem_singleton_iff.mp h)
    rw [him,hz0im] at hh
    linarith
  have hclosure : z0 ∈ closure ({ξ | f ξ=g ξ} \ {z0}) :=
    mem_closure_of_tendsto (verticalApproximation_tendsto z0) (Eventually.of_forall hseq)
  exact (hf.analyticOnNhd positiveImaginaryDomain_isOpen).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd positiveImaginaryDomain_isOpen) positiveImaginaryDomain_isPreconnected hz0 hclosure

end EllipticLaw
