module

public import EllipticLaw.Appendix.CenteringBounds
public import EllipticLaw.Appendix.TruncatedMoments

/-! # Appendix A.5: product approximation survives centering the redrawn pair -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exhaustion_eventually_positive_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) : ∀ᶠ n in atTop, μ (E n) ≠ 0 := by
  have h := exhaustion_probability_tendsto_one μ E hE hmono hcover
  filter_upwards [(tendsto_order.mp h).1 (1 / 2) (by norm_num)] with n hn
  intro hz
  have he : μ.real (E n) = 0 := by simp [Measure.real, hz]
  linarith

theorem centered_redraw_error_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) {f : Ω → ℂ} (hf : MemLp f 2 μ)
    (hfc : (∫ x, f x ∂μ) = 0) :
    Tendsto (fun n => ∫ ω : Ω × Ω,
      ‖f ω.1 - (f (redrawState (E n) ω) - ∫ x, f x ∂cond μ (E n))‖ ^ 2
      ∂redrawCoupling μ (E n)) atTop (nhds 0) := by
  let a (n : ℕ) := ∫ x, f x ∂cond μ (E n)
  have ha : Tendsto a atTop (nhds 0) := by
    have h := conditional_integral_exhaustion_tendsto μ E hE hmono hcover (hf.integrable (by norm_num))
    rwa [hfc] at h
  have ha2 : Tendsto (fun n => ‖a n‖ ^ 2) atTop (nhds 0) := by simpa using ha.norm.pow 2
  have hR := redraw_mean_square_tendsto_zero μ E hE hmono hcover hf
  have hlim := (hR.const_mul 2).add (ha2.const_mul 2)
  simp only [mul_zero, zero_add] at hlim
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) _ hlim
  filter_upwards [exhaustion_eventually_positive_mass μ E hE hmono hcover] with n hn
  have := cond_isProbabilityMeasure (μ := μ) hn
  have : IsProbabilityMeasure (redrawCoupling μ (E n)) := by unfold redrawCoupling; infer_instance
  exact mean_square_centering_comparison (redrawCoupling μ (E n)) (hf.comp_fst (cond μ (E n)))
    (memLp_redraw_observable μ (E n) (hE n) hn hf) (a n)

set_option maxHeartbeats 1000000 in
theorem centered_redraw_product_error_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcover : (⋃ n, E n) = Set.univ) {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfg : MemLp (fun x => f x * g x) 2 μ)
    (hfc : (∫ x, f x ∂μ) = 0) (hgc : (∫ x, g x ∂μ) = 0) :
    Tendsto (fun n => ∫ ω : Ω × Ω,
      ‖f ω.1 * g ω.1 -
        (f (redrawState (E n) ω) - ∫ x, f x ∂cond μ (E n)) *
        (g (redrawState (E n) ω) - ∫ x, g x ∂cond μ (E n))‖ ^ 2
      ∂redrawCoupling μ (E n)) atTop (nhds 0) := by
  let a (n : ℕ) := ∫ x, f x ∂cond μ (E n)
  let b (n : ℕ) := ∫ x, g x ∂cond μ (E n)
  have ha : Tendsto a atTop (nhds 0) := by
    have h := conditional_integral_exhaustion_tendsto μ E hE hmono hcover (hf.integrable (by norm_num))
    rwa [hfc] at h
  have hb : Tendsto b atTop (nhds 0) := by
    have h := conditional_integral_exhaustion_tendsto μ E hE hmono hcover (hg.integrable (by norm_num))
    rwa [hgc] at h
  have ha2 : Tendsto (fun n => ‖a n‖ ^ 2) atTop (nhds 0) := by simpa using ha.norm.pow 2
  have hb2 : Tendsto (fun n => ‖b n‖ ^ 2) atTop (nhds 0) := by simpa using hb.norm.pow 2
  have hfi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfm := conditional_integral_exhaustion_tendsto μ E hE hmono hcover hfi
  have hgm := conditional_integral_exhaustion_tendsto μ E hE hmono hcover hgi
  let R (n : ℕ) := ∫ ω : Ω × Ω,
    ‖f ω.1 * g ω.1 - f (redrawState (E n) ω) * g (redrawState (E n) ω)‖ ^ 2 ∂redrawCoupling μ (E n)
  have hR : Tendsto R atTop (nhds 0) :=
    redraw_mean_square_tendsto_zero μ E hE hmono hcover (f := fun x => f x * g x) hfg
  have hlim : Tendsto (fun n => 2 * R n + 8 *
      (‖a n‖ ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂cond μ (E n)) +
        ‖b n‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂cond μ (E n)) + ‖a n‖ ^ 2 * ‖b n‖ ^ 2))
      atTop (nhds 0) := by
    have h := (hR.const_mul 2).add ((((ha2.mul hgm).add (hb2.mul hfm)).add (ha2.mul hb2)).const_mul 8)
    simpa only [zero_mul, mul_zero, zero_add] using h
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => sq_nonneg _))) _ hlim
  filter_upwards [exhaustion_eventually_positive_mass μ E hE hmono hcover] with n hn
  have := cond_isProbabilityMeasure (μ := μ) hn
  have : IsProbabilityMeasure (redrawCoupling μ (E n)) := by unfold redrawCoupling; infer_instance
  have hF := hfg.comp_fst (cond μ (E n))
  have hrawf := memLp_redraw_observable μ (E n) (hE n) hn hf
  have hrawg := memLp_redraw_observable μ (E n) (hE n) hn hg
  have hrawfg := memLp_redraw_observable μ (E n) (hE n) hn (f := fun x => f x * g x) hfg
  have hbound := mean_square_centered_product_comparison (redrawCoupling μ (E n))
    hF hrawf hrawg hrawfg (a n) (b n)
  have hfcnd := memLp_cond_of_memLp μ (E n) hn hf
  have hgcnd := memLp_cond_of_memLp μ (E n) hn hg
  have hficnd := (memLp_two_iff_integrable_sq_norm hfcnd.aestronglyMeasurable).mp hfcnd
  have hgicnd := (memLp_two_iff_integrable_sq_norm hgcnd.aestronglyMeasurable).mp hgcnd
  have hfint := integral_redraw_observable μ (E n) (hE n) hn (fun x => ‖f x‖ ^ 2) hficnd.aestronglyMeasurable
  have hgint := integral_redraw_observable μ (E n) (hE n) hn (fun x => ‖g x‖ ^ 2) hgicnd.aestronglyMeasurable
  rw [hfint, hgint] at hbound
  exact hbound

theorem PairLaw.centered_redraw_UV_error_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 * P.V ω.1 -
        (P.U (redrawState (P.truncationSet n) ω) - ∫ x, P.U x ∂cond P.law (P.truncationSet n)) *
        (P.V (redrawState (P.truncationSet n) ω) - ∫ x, P.V x ∂cond P.law (P.truncationSet n))‖ ^ 2
      ∂redrawCoupling P.law (P.truncationSet n)) atTop (nhds 0) :=
  centered_redraw_product_error_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_U P.memLp_V P.memLp_UV P.centered_U P.centered_V

theorem PairLaw.centered_redraw_U_error_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 - (P.U (redrawState (P.truncationSet n) ω) - ∫ x, P.U x ∂cond P.law (P.truncationSet n))‖ ^ 2
      ∂redrawCoupling P.law (P.truncationSet n)) atTop (nhds 0) :=
  centered_redraw_error_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_U P.centered_U

theorem PairLaw.centered_redraw_V_error_tendsto (P : PairLaw) :
    Tendsto (fun n => ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.V ω.1 - (P.V (redrawState (P.truncationSet n) ω) - ∫ x, P.V x ∂cond P.law (P.truncationSet n))‖ ^ 2
      ∂redrawCoupling P.law (P.truncationSet n)) atTop (nhds 0) :=
  centered_redraw_error_tendsto P.law P.truncationSet P.truncationSet_measurable
    P.truncationSet_monotone P.truncationSet_cover P.memLp_V P.centered_V

theorem DiagonalLaw.centered_redraw_error_tendsto (D : DiagonalLaw) :
    Tendsto (fun n => ∫ ω : Coordinates D.dim × Coordinates D.dim,
      ‖D.label ω.1 - (D.label (redrawState (D.truncationSet n) ω) -
        ∫ x, D.label x ∂cond D.law (D.truncationSet n))‖ ^ 2
      ∂redrawCoupling D.law (D.truncationSet n)) atTop (nhds 0) :=
  EllipticLaw.centered_redraw_error_tendsto D.law D.truncationSet D.truncationSet_measurable
    D.truncationSet_monotone D.truncationSet_cover D.memLp_label D.centered

end EllipticLaw
