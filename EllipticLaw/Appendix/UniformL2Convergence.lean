module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Uniform L2 bounds upgrade almost-everywhere convergence to local L1 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem unifIntegrable_one_of_eLpNorm_two_bound {α E K : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (f : K → α → E)
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ k, eLpNorm (f k) 2 μ ≤ C) : UnifIntegrable f 1 μ := by
  have hlim : Tendsto (fun δ : ℝ≥0∞ => C * δ ^ (1 / 2 : ℝ)) (nhds 0) (nhds 0) := by
    have hh := ((ENNReal.continuous_const_mul hC).comp
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)))).tendsto (0 : ℝ≥0∞)
    simpa using! hh
  unfold UnifIntegrable
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) _
  intro δ
  apply iSup_le
  intro k
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s)
    (f := f k) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf k).restrict
  have hm : (μ.restrict s) Set.univ ≤ δ := by simpa only [Measure.restrict_apply_univ] using! hs
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hh
  exact hh.trans (mul_le_mul ((eLpNorm_restrict_le (f k) 2 μ s).trans (hbound k))
    (ENNReal.rpow_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by positivity) (by positivity))

theorem tendsto_L1_of_eLpNorm_two_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (hbound : ∀ n, eLpNorm (f n) 2 μ ≤ C)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (nhds 0) := by
  have hgb : eLpNorm g 2 μ ≤ C := Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall hbound) hf hg hconv
  have hg2 : MemLp g 2 μ := hgb.trans_lt (lt_top_iff_ne_top.mpr hC)
  have hui := unifIntegrable_one_of_eLpNorm_two_bound μ f hf C hC hbound
  have hh := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    hf (hg2.mono_exponent (by norm_num)) hui hconv
  have hreal := (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp hh
  have he (n : ℕ) : (eLpNorm (f n - g) 1 μ).toReal = ∫ x, |f n x - g x| ∂μ := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hf n).sub hg),
      ← integral_norm_eq_lintegral_enorm ((hf n).sub hg)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  simpa only [Function.comp_def, he, ENNReal.toReal_zero] using! hreal

end EllipticLaw
