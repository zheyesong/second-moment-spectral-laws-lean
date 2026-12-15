module

public import EllipticLaw.Section4.UpperBlockDyson

/-! # Convexity of the finite zero-height potential in logarithmic activities -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logActivityDysonPotential (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℝ) : ℝ :=
  zeroHeightDysonPotential S (fun i => Real.exp (a i)) hS (fun i => Real.exp_pos _)

theorem edgeVariationalFunctional_logActivity_affine (S x : Profile ι)
    (u v : ι → ℝ) (a b : ℝ) (hab : a + b = 1) :
    edgeVariationalFunctional S (fun i => Real.exp ((a • u + b • v) i)) x =
      a * edgeVariationalFunctional S (fun i => Real.exp (u i)) x +
        b * edgeVariationalFunctional S (fun i => Real.exp (v i)) x := by
  unfold edgeVariationalFunctional
  simp only [Real.log_exp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have h₁ : (∑ i, (1 - ∑ j, x i j) * (a * u i)) = a * ∑ i, (1 - ∑ j, x i j) * u i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₂ : (∑ i, (1 - ∑ j, x i j) * (b * v i)) = b * ∑ i, (1 - ∑ j, x i j) * v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₁, h₂]
  have hb : b = 1 - a := by linarith
  rw [hb]
  ring

theorem logActivityDysonPotential_convex (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j) :
    ConvexOn ℝ Set.univ (logActivityDysonPotential S hS) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S
    (fun i => Real.exp ((a • u + b • v) i)) hS (fun i => Real.exp_pos _)
  change logActivityDysonPotential S hS (a • u + b • v) ≤
    a * logActivityDysonPotential S hS u + b * logActivityDysonPotential S hS v
  change edgeVariationalFunctional S (fun i => Real.exp ((a • u + b • v) i)) x =
    logActivityDysonPotential S hS (a • u + b • v) at he
  rw [← he, edgeVariationalFunctional_logActivity_affine S x u v a b hab]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (zeroHeightDysonPotential_variational_upper hS (fun i => Real.exp_pos (u i)) hx) ha)
    (mul_le_mul_of_nonneg_left (zeroHeightDysonPotential_variational_upper hS (fun i => Real.exp_pos (v i)) hx) hb)

end EllipticLaw.Section4
