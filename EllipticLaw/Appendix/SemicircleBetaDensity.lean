module

public import EllipticLaw.Appendix.SemicircleMoments
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The beta-square-root density underlying the semicircle comparison law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem beta_half_three_halves : beta (1 / 2 : ℝ) (3 / 2 : ℝ) = Real.pi / 2 := by
  have hΓ2 : Real.Gamma (2 : ℝ) = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  have hΓ3 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  unfold beta
  rw [show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, hΓ2, hΓ3, Real.Gamma_one_half_eq, div_one]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem square_image_unit_Ioo : (fun x : ℝ => x ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1, hu.2]⟩
  · intro hx
    refine ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx.1, (by nlinarith [hx.2, Real.sq_sqrt hx.1.le, sq_nonneg (Real.sqrt x - 1)] : Real.sqrt x < 1)⟩, Real.sq_sqrt hx.1.le⟩

theorem square_injOn_unit_Ioo : Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy

theorem beta_half_density_square_jacobian {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (2 * u) * betaPDFReal (1 / 2 : ℝ) (3 / 2 : ℝ) (u ^ 2) =
      (4 / Real.pi) * Real.sqrt (1 - u ^ 2) := by
  have hu : 0 < u ^ 2 ∧ u ^ 2 < 1 := ⟨sq_pos_of_pos hu0, by nlinarith⟩
  have hp1 : (u ^ 2) ^ ((1 / 2 : ℝ) - 1) = u⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg u),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos hu0]
  have hp2 : (1 - u ^ 2) ^ ((3 / 2 : ℝ) - 1) = Real.sqrt (1 - u ^ 2) := by
    rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  rw [betaPDFReal, ite_eq_left hu, beta_half_three_halves, hp1, hp2]
  field_simp
  ring

end EllipticLaw
