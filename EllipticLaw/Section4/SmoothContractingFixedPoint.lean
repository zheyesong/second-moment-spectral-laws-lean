module

public import EllipticLaw.Section4.FixedPointContinuity
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Banach

/-! # A smooth local fixed point when the state derivative is a strict contraction -/

@[expose] public section
noncomputable section
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem continuousLinearMap_id_sub_invertible (L : V →L[ℝ] V) (hL : ‖L‖ < 1) :
    (ContinuousLinearMap.id ℝ V - L).IsInvertible := by
  obtain ⟨A, hA⟩ := IsUnit.one_sub_of_norm_lt_one hL
  exact ⟨ContinuousLinearEquiv.ofUnit A, hA⟩

theorem exists_smooth_local_fixed_point (f : E × V → V) (p₀ : E) (x₀ : V)
    (hc : ContDiffAt ℝ 1 f (p₀, x₀)) (hf : f (p₀, x₀) = x₀)
    (hn : ‖fderiv ℝ (fun x => f (p₀, x)) x₀‖ < 1) :
    ∃ ψ : E → V, ContDiffAt ℝ 1 ψ p₀ ∧ ψ p₀ = x₀ ∧
      ∀ᶠ p in nhds p₀, f (p, ψ p) = ψ p := by
  let H : E × V → V := fun p => p.2 - f p
  have hH : ContDiffAt ℝ 1 H (p₀, x₀) := contDiffAt_snd.sub hc
  have hpair : HasFDerivAt (fun x : V => (p₀, x)) (ContinuousLinearMap.inr ℝ E V) x₀ := by
    convert (hasFDerivAt_const p₀ x₀).prodMk (hasFDerivAt_id x₀) using 1 <;>
      (first | rfl | (ext x <;> rfl))
  have hpart : DifferentiableAt ℝ (fun x => f (p₀, x)) x₀ :=
    ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp x₀ hpair).differentiableAt
  have hHpart := (hH.differentiableAt (by norm_num)).hasFDerivAt.comp x₀ hpair
  have hHpart' : HasFDerivAt (fun x => H (p₀, x))
      (ContinuousLinearMap.id ℝ V - fderiv ℝ (fun x => f (p₀, x)) x₀) x₀ :=
    (hasFDerivAt_id x₀).sub hpart.hasFDerivAt
  have he : fderiv ℝ H (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ E V =
      ContinuousLinearMap.id ℝ V - fderiv ℝ (fun x => f (p₀, x)) x₀ :=
    hHpart.unique hHpart'
  have hi : (fderiv ℝ H (p₀, x₀) ∘L ContinuousLinearMap.inr ℝ E V).IsInvertible := by
    rw [he]
    exact continuousLinearMap_id_sub_invertible _ hn
  let ψ := hH.implicitFunction (by norm_num) hi
  refine ⟨ψ, hH.contDiffAt_implicitFunction (by norm_num) hi,
    hH.implicitFunction_apply_self (by norm_num) hi, ?_⟩
  filter_upwards [hH.eventually_apply_implicitFunction (by norm_num) hi] with p hp
  change ψ p - f (p, ψ p) = x₀ - f (p₀, x₀) at hp
  rw [hf, sub_self] at hp
  exact (sub_eq_zero.mp hp).symm

end EllipticLaw.Section4
