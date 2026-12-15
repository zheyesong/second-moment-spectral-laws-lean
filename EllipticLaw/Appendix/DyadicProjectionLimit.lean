module

public import EllipticLaw.Appendix.DyadicProjectionFourthBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Characteristic functions converge under expanding coordinate-cube truncation -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators NNReal ENNReal Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem dyadic_cube_charFun_tendsto {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (l : Fin d → ℝ) (t : ℝ) :
    Tendsto (fun N => charFun ((μ.restrict (realCoordinateCube d ((2 : ℝ) ^ N))).map
      (realCoordinateForm l)) t) atTop (nhds (charFun (μ.map (realCoordinateForm l)) t)) := by
  let F : (Fin d → ℝ) → ℂ := fun x => Complex.exp ((t * realCoordinateForm l x : ℝ) * Complex.I)
  have hf : Measurable (realCoordinateForm l) := by unfold realCoordinateForm; fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hFnorm : ∀ x, ‖F x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hpow : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpoint : ∀ x : Fin d → ℝ,
      Tendsto (fun N => (realCoordinateCube d ((2 : ℝ) ^ N)).indicator F x) atTop (nhds (F x)) := by
    intro x
    have hevent := hpow.eventually (eventually_ge_atTop (∑ i, |x i|))
    apply tendsto_const_nhds.congr'
    filter_upwards [hevent] with N hN
    have hx : x ∈ realCoordinateCube d ((2 : ℝ) ^ N) := by
      intro i
      exact (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans hN
    simp only [Set.indicator_of_mem hx]
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun N => (hF.indicator (realCoordinateCube_measurable d ((2 : ℝ) ^ N))).aestronglyMeasurable)
    (integrable_const 1)
    (fun N => ae_of_all _ fun x => by
      by_cases hx : x ∈ realCoordinateCube d ((2 : ℝ) ^ N)
      · rw [Set.indicator_of_mem hx, hFnorm]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        norm_num)
    (ae_of_all _ hpoint)
  have hc (N : ℕ) : charFun ((μ.restrict (realCoordinateCube d ((2 : ℝ) ^ N))).map
      (realCoordinateForm l)) t = ∫ x, (realCoordinateCube d ((2 : ℝ) ^ N)).indicator F x ∂μ := by
    rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop),
      integral_indicator (realCoordinateCube_measurable d ((2 : ℝ) ^ N))]
    simp only [F, Complex.ofReal_mul]
  have he : charFun (μ.map (realCoordinateForm l)) t = ∫ x, F x ∂μ := by
    rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
    simp only [F, Complex.ofReal_mul]
  simpa only [← hc, ← he] using! hlim

theorem characteristic_fourth_integrable_finite_measure (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Integrable (fun t => ‖charFun μ t‖ ^ 4) ν := by
  apply Integrable.of_bound (by fun_prop) (μ.real Set.univ ^ 4)
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖charFun μ t‖ ^ 4)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le (μ := μ) t) 4

end EllipticLaw
