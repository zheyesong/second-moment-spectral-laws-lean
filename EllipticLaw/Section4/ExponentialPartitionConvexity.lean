module

public import EllipticLaw.Section4.ExponentialPartition
public import Mathlib.Analysis.Convex.Function

/-! # Convexity of finite log exponential partitions directly from Gibbs entropy -/

@[expose] public section
noncomputable section

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem exponentialLogPartition_convex {I : Type*} [Fintype I] (c k : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hPos : ∃ i, 0 < c i) :
    ConvexOn ℝ Set.univ (exponentialLogPartition c k) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let P := exponentialGibbsLaw c k hc hPos (a * x + b * y)
  have hs : ∀ i, c i = 0 → P.mass i = 0 := exponentialGibbsLaw_supported c k hc hPos (a * x + b * y)
  have h₁ := exponentialEnergy_le_logPartition P hc hPos k x hs
  have h₂ := exponentialEnergy_le_logPartition P hc hPos k y hs
  have hExact := exponentialGibbsLaw_energy c k hc hPos (a * x + b * y)
  have hAffine := exponentialEnergy_affine P c k x y a b hab
  change exponentialLogPartition c k (a * x + b * y) ≤
    a * exponentialLogPartition c k x + b * exponentialLogPartition c k y
  rw [← hExact]
  change exponentialEnergy P c k (a * x + b * y) ≤ _
  rw [hAffine]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

end EllipticLaw.Section4
