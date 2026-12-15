module

public import EllipticLaw.Appendix.ProductBernsteinConcentration
public import EllipticLaw.Appendix.ResamplingCentering

/-! # The product martingale concentration theorem with resampling hypotheses -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem product_process_concentration_of_resampling (q K : ℝ) (hq : 0 < q) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : (n : ℕ) → (Fin n → Ω) → ℝ),
      (∀ n, Measurable (M n)) → (∀ ω, M 0 ω = 0) →
      (∀ n, ∀ᵐ ω ∂iidPrefixMeasure μ n,
        Integrable (fun x => M (n + 1) (Fin.cons x ω)) μ ∧
        (∫ x, M (n + 1) (Fin.cons x ω) ∂μ) = M n ω ∧
        Integrable (fun p : Ω × Ω => Real.exp (q *
          |M (n + 1) (Fin.cons p.1 ω) - M (n + 1) (Fin.cons p.2 ω)|)) (μ.prod μ) ∧
        (∫ p : Ω × Ω, Real.exp (q *
          |M (n + 1) (Fin.cons p.1 ω) - M (n + 1) (Fin.cons p.2 ω)|) ∂μ.prod μ) ≤ K) →
      ∀ n : ℕ,
      (∀ s : ℝ, 0 ≤ s → (iidPrefixMeasure μ n).real {ω | s ≤ |M n ω|} ≤
        2 * Real.exp (-c * min (s ^ 2 / (n + 1)) s)) ∧
      Integrable (fun ω => M n ω ^ 4) (iidPrefixMeasure μ n) ∧
        (∫ ω, M n ω ^ 4 ∂iidPrefixMeasure μ n) ≤ C * (n + 1) ^ 2 := by
  obtain ⟨c, C, hc, hC, hh⟩ := product_process_bernstein_concentration q K hq hK
  refine ⟨c, C, hc, hC, ?_⟩
  intro Ω _ μ _ M hM hzero hstep
  apply hh Ω μ M hM hzero
  intro n
  filter_upwards [hstep n] with ω hω
  have hpair : Measurable (fun x : Ω => (ω, x)) := measurable_const.prodMk measurable_id
  have hm : Measurable (fun x : Ω => M (n + 1) (Fin.cons x ω)) := by
    simpa only [iidPrefixCons, Function.comp_def] using!
      (hM (n + 1)).comp ((iidPrefixCons_measurePreserving μ n).measurable.comp hpair)
  have hcent := resampling_centered_exponentialMoment μ hm hω.1 hq.le hω.2.2.1
  rw [hω.2.1] at hcent
  refine ⟨hω.1.sub (integrable_const _), ?_, hcent.1, hcent.2.trans hω.2.2.2⟩
  rw [integral_sub hω.1 (integrable_const _), hω.2.1]
  simp

end EllipticLaw
