module

public import EllipticLaw.Appendix.BoundedPairApproximation
public import EllipticLaw.Appendix.BoundedDiagonalApproximation

/-! # Appendix A.5: uniform mixed moments and the precise distances used in (3.11) -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coupling_square_error_integrable {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure (Ω × Ω)) (μ ν : Measure Ω)
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    {f : Ω → ℂ} (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν) :
    Integrable (fun ω : Ω × Ω => ‖f ω.1 - f ω.2‖ ^ 2) π := by
  have hF := hμ.comp_measurePreserving (show MeasurePreserving Prod.fst π μ from ⟨measurable_fst, hfst⟩)
  have hG := hν.comp_measurePreserving (show MeasurePreserving Prod.snd π ν from ⟨measurable_snd, hsnd⟩)
  simpa only [Function.comp_def, Pi.sub_apply] using memLp_norm_square_integrable (hF.sub hG)

instance PairLaw.boundedApproximationCoupling_probability (P : PairLaw) (n : ℕ) :
    IsProbabilityMeasure (P.boundedApproximationCoupling n) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [P.boundedApproximationCoupling_fst n]
  infer_instance

instance DiagonalLaw.boundedApproximationCoupling_probability (D : DiagonalLaw) (n : ℕ) :
    IsProbabilityMeasure (D.boundedApproximationCoupling n) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [D.boundedApproximationCoupling_fst n]
  infer_instance

def PairLaw.approximationDistance (P : PairLaw) (n : ℕ) : ℝ :=
  Real.sqrt ((∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.U ω.1 - P.U ω.2‖ ^ 2 ∂P.boundedApproximationCoupling n) +
    (∫ ω : Coordinates P.dim × Coordinates P.dim, ‖P.V ω.1 - P.V ω.2‖ ^ 2 ∂P.boundedApproximationCoupling n) +
    (∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2 ∂P.boundedApproximationCoupling n))

theorem PairLaw.approximationDistance_tendsto (P : PairLaw) :
    Tendsto P.approximationDistance atTop (nhds 0) := by
  have h := ((P.boundedApproximation_U_error_tendsto.add P.boundedApproximation_V_error_tendsto).add
    P.boundedApproximation_UV_error_tendsto).sqrt
  change Tendsto (fun n => P.approximationDistance n) atTop (nhds 0)
  simpa only [PairLaw.approximationDistance, add_zero, Real.sqrt_zero] using h

theorem PairLaw.approximationDistance_sq (P : PairLaw) (n : ℕ) :
    P.approximationDistance n ^ 2 = ∫ ω : Coordinates P.dim × Coordinates P.dim,
      ‖P.U ω.1 - P.U ω.2‖ ^ 2 + ‖P.V ω.1 - P.V ω.2‖ ^ 2 +
        ‖P.U ω.1 * P.V ω.1 - P.U ω.2 * P.V ω.2‖ ^ 2 ∂P.boundedApproximationCoupling n := by
  have hU := coupling_square_error_integrable _ _ _ (P.boundedApproximationCoupling_fst n)
    (P.boundedApproximationCoupling_snd n) P.memLp_U (P.boundedApproximation n).memLp_U
  have hV := coupling_square_error_integrable _ _ _ (P.boundedApproximationCoupling_fst n)
    (P.boundedApproximationCoupling_snd n) P.memLp_V (P.boundedApproximation n).memLp_V
  have hUV := coupling_square_error_integrable _ _ _ (P.boundedApproximationCoupling_fst n)
    (P.boundedApproximationCoupling_snd n) P.memLp_UV (P.boundedApproximation n).memLp_UV
  have h1 := integral_add' hU hV
  have h2 := integral_add' (hU.add hV) hUV
  simp only [Pi.add_apply] at h1 h2
  rw [h2, h1]
  exact Real.sq_sqrt (by positivity)

def DiagonalLaw.approximationDistance (D : DiagonalLaw) (n : ℕ) : ℝ :=
  Real.sqrt (∫ ω : Coordinates D.dim × Coordinates D.dim,
    ‖D.label ω.1 - D.label ω.2‖ ^ 2 ∂D.boundedApproximationCoupling n)

theorem DiagonalLaw.approximationDistance_tendsto (D : DiagonalLaw) :
    Tendsto D.approximationDistance atTop (nhds 0) := by
  change Tendsto (fun n => D.approximationDistance n) atTop (nhds 0)
  simpa only [DiagonalLaw.approximationDistance, Real.sqrt_zero] using D.boundedApproximation_label_error_tendsto.sqrt

theorem approximationDistance_sum_tendsto (P : PairLaw) (D : DiagonalLaw) :
    Tendsto (fun n => P.approximationDistance n + D.approximationDistance n) atTop (nhds 0) := by
  simpa only [add_zero] using P.approximationDistance_tendsto.add D.approximationDistance_tendsto

theorem approximationDistance_sum_eventually_le_one (P : PairLaw) (D : DiagonalLaw) :
    ∀ᶠ n in atTop, P.approximationDistance n + D.approximationDistance n ≤ 1 :=
  ((tendsto_order.mp (approximationDistance_sum_tendsto P D)).2 1 (by norm_num)).mono (fun _ h => h.le)

theorem PairLaw.boundedApproximation_uniform_mixed_moment (P : PairLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (∫ x, ‖(P.boundedApproximation n).U x * (P.boundedApproximation n).V x‖ ^ 2
      ∂(P.boundedApproximation n).law) ≤ C := by
  obtain ⟨C, hC⟩ := P.boundedApproximation_mixed_second_moment_tendsto.bddAbove_range
  have hC0 : 0 ≤ C := (integral_nonneg (fun _ => sq_nonneg _)).trans (hC (Set.mem_range_self 0))
  exact ⟨C + 1, by linarith, fun n => (hC (Set.mem_range_self n)).trans (by linarith)⟩

theorem PairLaw.boundedApproximation_uniform_gamma_lower (P : PairLaw) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (P.boundedApproximation n).gamma := by
  have h := P.boundedApproximation_gamma_tendsto.inv₀ P.gamma_pos.ne'
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hCpos : 0 < C := (inv_pos.mpr (P.boundedApproximation 0).gamma_pos).trans_le (hC (Set.mem_range_self 0))
  refine ⟨C⁻¹, inv_pos.mpr hCpos, ?_⟩
  intro n
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (P.boundedApproximation n).gamma_pos) (hC (Set.mem_range_self n))

end EllipticLaw
