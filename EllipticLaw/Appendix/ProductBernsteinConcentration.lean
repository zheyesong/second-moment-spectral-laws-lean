module

public import EllipticLaw.Appendix.ProductMGFIteration
public import EllipticLaw.Appendix.BernsteinDimensionBounds

/-! # Bernstein concentration for centered product martingale increments -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem product_process_local_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : (n : ℕ) → (Fin n → Ω) → ℝ) (hM : ∀ n, Measurable (M n))
    (hzero : ∀ ω, M 0 ω = 0) {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hstep : ∀ n, ∀ᵐ ω ∂iidPrefixMeasure μ n,
      Integrable (fun x => M (n + 1) (Fin.cons x ω) - M n ω) μ ∧
      (∫ x, M (n + 1) (Fin.cons x ω) - M n ω ∂μ) = 0 ∧
      Integrable (fun x => Real.exp (q * |M (n + 1) (Fin.cons x ω) - M n ω|)) μ ∧
      (∫ x, Real.exp (q * |M (n + 1) (Fin.cons x ω) - M n ω|) ∂μ) ≤ K)
    (n : ℕ) {t : ℝ} (ht : |t| ≤ q / 2) :
    Integrable (fun ω => Real.exp (t * M n ω)) (iidPrefixMeasure μ n) ∧
      mgf (M n) (iidPrefixMeasure μ n) t ≤ Real.exp ((n : ℝ) * (8 * K / q ^ 2) * t ^ 2) := by
  apply product_conditional_mgf_iteration μ M hM hzero (fun k s hs => ?_) n ht
  filter_upwards [hstep k] with ω hω
  have hm : Measurable (fun x => M (k + 1) (Fin.cons x ω) - M k ω) := by
    have hpair : Measurable (fun x : Ω => (ω, x)) := measurable_const.prodMk measurable_id
    have hh : Measurable (fun x : Ω => M (k + 1) (iidPrefixCons k (ω, x)) - M k ω) :=
      ((hM (k + 1)).comp ((iidPrefixCons_measurePreserving μ k).measurable.comp hpair)).sub measurable_const
    simpa only [iidPrefixCons, Function.comp_def] using! hh
  exact local_mgf_bound_of_exponentialMoment μ hm hω.1 hω.2.1 hq hK hω.2.2.1 hω.2.2.2 hs

theorem product_process_bernstein_concentration (q K : ℝ) (hq : 0 < q) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : (n : ℕ) → (Fin n → Ω) → ℝ),
      (∀ n, Measurable (M n)) → (∀ ω, M 0 ω = 0) →
      (∀ n, ∀ᵐ ω ∂iidPrefixMeasure μ n,
        Integrable (fun x => M (n + 1) (Fin.cons x ω) - M n ω) μ ∧
        (∫ x, M (n + 1) (Fin.cons x ω) - M n ω ∂μ) = 0 ∧
        Integrable (fun x => Real.exp (q * |M (n + 1) (Fin.cons x ω) - M n ω|)) μ ∧
        (∫ x, Real.exp (q * |M (n + 1) (Fin.cons x ω) - M n ω|) ∂μ) ≤ K) →
      ∀ n : ℕ,
      (∀ s : ℝ, 0 ≤ s → (iidPrefixMeasure μ n).real {ω | s ≤ |M n ω|} ≤
        2 * Real.exp (-c * min (s ^ 2 / (n + 1)) s)) ∧
      Integrable (fun ω => M n ω ^ 4) (iidPrefixMeasure μ n) ∧
        (∫ ω, M n ω ^ 4 ∂iidPrefixMeasure μ n) ≤ C * (n + 1) ^ 2 := by
  let A : ℝ := 8 * K / q ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨c, C, hc, hC, hh⟩ := bernstein_dimension_bounds A (q / 2) hA (by positivity)
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω _ μ _ M hM hzero hstep n
  apply hh (Fin n → Ω) (iidPrefixMeasure μ n) (M n) (hM n) (n + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  intro t ht
  have hb := product_process_local_mgf μ M hM hzero hq hK.le hstep n ht
  refine ⟨hb.1, hb.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hh : (n : ℝ) ≤ n + 1 := by linarith
  have hm := mul_le_mul_of_nonneg_right hh (mul_nonneg hA.le (sq_nonneg t))
  convert hm using 1 <;> dsimp only [A] <;> ring

end EllipticLaw
