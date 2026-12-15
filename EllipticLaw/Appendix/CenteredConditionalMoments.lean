module

public import EllipticLaw.Appendix.MeanSquareMoments
public import EllipticLaw.Appendix.CenteredRedraw

/-! # Appendix A.5: centered conditional second moments, including the mixed product -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
theorem centered_conditional_second_moment_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) {f : Ω → ℂ} (hf : MemLp f 2 μ)
    (hfc : (∫ x, f x ∂μ) = 0) :
    Tendsto (fun n => ∫ x, ‖f x - ∫ y, f y ∂cond μ (E n)‖ ^ 2 ∂cond μ (E n))
      atTop (nhds (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hpos := exhaustion_eventually_positive_mass μ E hE hmono hcover
  let F (n : ℕ) (ω : Ω × Ω) := f ω.1
  let G (n : ℕ) (ω : Ω × Ω) := f (redrawState (E n) ω) - ∫ x, f x ∂cond μ (E n)
  have hF : ∀ᶠ n in atTop, MemLp (F n) 2 (redrawCoupling μ (E n)) := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := μ) hn
    exact hf.comp_fst (cond μ (E n))
  have hG : ∀ᶠ n in atTop, MemLp (G n) 2 (redrawCoupling μ (E n)) := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := μ) hn
    have : IsProbabilityMeasure (redrawCoupling μ (E n)) := by unfold redrawCoupling; infer_instance
    exact (memLp_redraw_observable μ (E n) (hE n) hn hf).sub (memLp_const _)
  have hA : Tendsto (fun n => ∫ ω, ‖F n ω‖ ^ 2 ∂redrawCoupling μ (E n))
      atTop (nhds (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := μ) hn
    simpa only [F, redrawCoupling, probReal_univ, one_smul] using
      (integral_fun_fst (μ := μ) (ν := cond μ (E n)) (fun x => ‖f x‖ ^ 2)).symm
  have h := second_moment_tendsto_of_mean_square (fun n => redrawCoupling μ (E n)) F G hF hG hA
    (centered_redraw_error_tendsto μ E hE hmono hcover hf hfc)
  apply h.congr'
  filter_upwards [hpos] with n hn
  have := cond_isProbabilityMeasure (μ := μ) hn
  have hc := (memLp_cond_of_memLp μ (E n) hn hf).sub (memLp_const (∫ x, f x ∂cond μ (E n)))
  exact integral_redraw_observable μ (E n) (hE n) hn
    (fun x => ‖f x - ∫ y, f y ∂cond μ (E n)‖ ^ 2) (memLp_norm_square_integrable hc).aestronglyMeasurable

set_option maxHeartbeats 1000000 in
theorem centered_conditional_product_second_moment_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfg : MemLp (fun x => f x * g x) 2 μ)
    (hfc : (∫ x, f x ∂μ) = 0) (hgc : (∫ x, g x ∂μ) = 0) :
    Tendsto (fun n => ∫ x,
      ‖(f x - ∫ y, f y ∂cond μ (E n)) * (g x - ∫ y, g y ∂cond μ (E n))‖ ^ 2 ∂cond μ (E n))
      atTop (nhds (∫ x, ‖f x * g x‖ ^ 2 ∂μ)) := by
  have hpos := exhaustion_eventually_positive_mass μ E hE hmono hcover
  let F (n : ℕ) (ω : Ω × Ω) := f ω.1 * g ω.1
  let G (n : ℕ) (ω : Ω × Ω) :=
    (f (redrawState (E n) ω) - ∫ x, f x ∂cond μ (E n)) *
      (g (redrawState (E n) ω) - ∫ x, g x ∂cond μ (E n))
  have hF : ∀ᶠ n in atTop, MemLp (F n) 2 (redrawCoupling μ (E n)) := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := μ) hn
    exact hfg.comp_fst (cond μ (E n))
  have hG : ∀ᶠ n in atTop, MemLp (G n) 2 (redrawCoupling μ (E n)) := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := μ) hn
    have : IsProbabilityMeasure (redrawCoupling μ (E n)) := by unfold redrawCoupling; infer_instance
    exact memLp_centered_product (redrawCoupling μ (E n)) (memLp_redraw_observable μ (E n) (hE n) hn hf)
      (memLp_redraw_observable μ (E n) (hE n) hn hg)
      (memLp_redraw_observable μ (E n) (hE n) hn (f := fun x => f x * g x) hfg) _ _
  have hA : Tendsto (fun n => ∫ ω, ‖F n ω‖ ^ 2 ∂redrawCoupling μ (E n))
      atTop (nhds (∫ x, ‖f x * g x‖ ^ 2 ∂μ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := μ) hn
    simpa only [F, redrawCoupling, probReal_univ, one_smul] using
      (integral_fun_fst (μ := μ) (ν := cond μ (E n)) (fun x => ‖f x * g x‖ ^ 2)).symm
  have h := second_moment_tendsto_of_mean_square (fun n => redrawCoupling μ (E n)) F G hF hG hA
    (centered_redraw_product_error_tendsto μ E hE hmono hcover hf hg hfg hfc hgc)
  apply h.congr'
  filter_upwards [hpos] with n hn
  have := cond_isProbabilityMeasure (μ := μ) hn
  have hc := memLp_centered_product (cond μ (E n)) (memLp_cond_of_memLp μ (E n) hn hf)
    (memLp_cond_of_memLp μ (E n) hn hg) (memLp_cond_of_memLp μ (E n) hn hfg)
    (∫ x, f x ∂cond μ (E n)) (∫ x, g x ∂cond μ (E n))
  exact integral_redraw_observable μ (E n) (hE n) hn
    (fun x => ‖(f x - ∫ y, f y ∂cond μ (E n)) * (g x - ∫ y, g y ∂cond μ (E n))‖ ^ 2)
    (memLp_norm_square_integrable hc).aestronglyMeasurable

end EllipticLaw
