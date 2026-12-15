module

public import EllipticLaw.Appendix.NormalizedCubeSumMoments
public import EllipticLaw.Appendix.WeakConcentrationLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Gaussian exponential concentration from the cube central limit theorem

The numerical constant is inessential for Section 3. It is independent of the
dimension and is obtained entirely from the proved uniform-cube LSI.
-/

@[expose] public section
noncomputable section
open scoped Topology
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gradientBound_square_control {d : ℕ} {F : Coordinates d → ℝ}
    (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L) (hgrad : ∀ x, ‖fderiv ℝ F x‖ ≤ L)
    (x : Coordinates d) : F x^2 ≤ 2*F 0^2+2*L^2*‖x‖^2 := by
  have hδ := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Set.univ) (f := F) (x := (0:Coordinates d)) (y := x)
    (fun y _ => hF.differentiable (by norm_num) y) (fun y _ => hgrad y)
    (convex_univ : Convex ℝ (Set.univ : Set (Coordinates d))) (Set.mem_univ _) (Set.mem_univ _)
  simp only [sub_zero,Real.norm_eq_abs] at hδ
  have ha : |F x| ≤ |F 0|+L*‖x‖ := by
    have hh := abs_add_le (F x-F 0) (F 0)
    rw [sub_add_cancel] at hh
    linarith
  have hs := (sq_le_sq₀ (abs_nonneg (F x)) (by positivity : 0 ≤ |F 0|+L*‖x‖)).mpr ha
  simp only [sq_abs] at hs
  nlinarith [sq_nonneg (|F 0|-L*‖x‖), sq_abs (F 0)]

theorem normalizedCubeSumLaw_mean_tendsto {d : ℕ} {F : Coordinates d → ℝ}
    (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L) (hgrad : ∀ x, ‖fderiv ℝ F x‖ ≤ L) :
    Integrable F (stdGaussian (Coordinates d)) ∧
      Tendsto (fun m => ∫ x, F x ∂normalizedCubeSumLaw d m) atTop
        (nhds (∫ x, F x ∂stdGaussian (Coordinates d))) := by
  let C := 2*F 0^2+2*L^2*d
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hi (m : ℕ) : Integrable F (normalizedCubeSumLaw d m) := by
    obtain ⟨B,hB⟩ := normalizedCubeSumLaw_ae_norm_bounded d m
    exact continuous_integrable_of_ae_norm_le _ hB hF.continuous
  have hi2 (m : ℕ) : Integrable (fun x => F x^2) (normalizedCubeSumLaw d m) := by
    obtain ⟨B,hB⟩ := normalizedCubeSumLaw_ae_norm_bounded d m
    exact continuous_integrable_of_ae_norm_le _ hB (hF.continuous.pow 2)
  have hb (m : ℕ) : (∫ x, F x^2 ∂normalizedCubeSumLaw d m) ≤ C := by
    have hnorm := memLp_norm_square_integrable (normalizedCubeSumLaw_memLp d m)
    have hh := integral_mono (hi2 m) ((integrable_const (2*F 0^2)).add
      (hnorm.const_mul (2*L^2))) (gradientBound_square_control hF hL hgrad)
    simp only [Pi.add_apply] at hh
    rw [integral_add (integrable_const _) (hnorm.const_mul _),integral_const,
      probReal_univ,one_smul,integral_const_mul] at hh
    exact hh.trans (by
      dsimp only [C]
      gcongr
      exact normalizedCubeSumLaw_norm_square_le d m)
  have hv := integral_nonneg_le_of_weak_upper
    (fun m => (normalizedCubeSumLaw d m).toProbabilityMeasure)
    (stdGaussian (Coordinates d)).toProbabilityMeasure (normalizedCubeSumLaw_tendsto d)
    (hF.continuous.pow 2) (fun x => sq_nonneg (F x)) hi2 hC tendsto_const_nhds hb
  have hν : Integrable F (stdGaussian (Coordinates d)) :=
    ((memLp_two_iff_integrable_sq hF.continuous.measurable.aestronglyMeasurable).mpr hv.1).integrable
      (by norm_num)
  refine ⟨hν,?_⟩
  exact integral_tendsto_of_weak_uniform_square
    (fun m => (normalizedCubeSumLaw d m).toProbabilityMeasure)
    (stdGaussian (Coordinates d)).toProbabilityMeasure (normalizedCubeSumLaw_tendsto d)
    hF.continuous hi hi2 hν hv.1 hC hb hv.2

theorem stdGaussian_mgf_bound {d : ℕ} {F : Coordinates d → ℝ}
    (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L) (hgrad : ∀ x, ‖fderiv ℝ F x‖ ≤ L)
    (t : ℝ) : Integrable (fun x => Real.exp (t*F x)) (stdGaussian (Coordinates d)) ∧
      mgf F (stdGaussian (Coordinates d)) t ≤
        Real.exp (t*(∫ x, F x ∂stdGaussian (Coordinates d))+12*L^2*t^2) := by
  apply mgf_bound_of_weak_limit
    (fun m => (normalizedCubeSumLaw d m).toProbabilityMeasure)
    (stdGaussian (Coordinates d)).toProbabilityMeasure (normalizedCubeSumLaw_tendsto d)
    hF.continuous (normalizedCubeSumLaw_mean_tendsto hF hL hgrad).2 t (12*L^2)
  · intro m
    obtain ⟨B,hB⟩ := normalizedCubeSumLaw_ae_norm_bounded d m
    exact continuous_integrable_of_ae_norm_le _ hB ((continuous_const.mul hF.continuous).rexp)
  · intro m
    exact normalizedCubeSumLaw_log_mgf_bound d m hF hL hgrad t

end EllipticLaw
