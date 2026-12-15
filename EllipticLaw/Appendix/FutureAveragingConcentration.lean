module

public import EllipticLaw.Appendix.FutureAveragingResampling
public import EllipticLaw.Appendix.ResamplingMGFStep
public import EllipticLaw.Appendix.ResamplingCentering
public import EllipticLaw.Appendix.LocalSubgaussianMGF
public import EllipticLaw.Appendix.BernsteinDimensionBounds

/-! # Concentration of a finite independent product observable from resampling bounds -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {E : Fin N → Type*} [∀ i, MeasurableSpace (E i)]

theorem futureAverage_conditional_mgf (μ : (i : Fin N) → Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => Real.exp (q *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|)) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, Real.exp (q *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|) ∂(μ i).prod (μ i)) ≤ K)
    (k : ℕ) (hk : k < N) (x : (j : Fin N) → E j)
    (hi : Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ))
    {t : ℝ} (ht : |t| ≤ q / 2) :
    Integrable (fun z : E ⟨k, hk⟩ => Real.exp (t *
      (futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) - futureAverage μ F k x))) (μ ⟨k, hk⟩) ∧
      (∫ z : E ⟨k, hk⟩, Real.exp (t *
        (futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) - futureAverage μ F k x)) ∂μ ⟨k, hk⟩) ≤
          Real.exp ((8 * K / q ^ 2) * t ^ 2) := by
  let i : Fin N := ⟨k, hk⟩
  let f : E i → ℝ := fun z => futureAverage μ F (k + 1) (Function.update x i z)
  have hcoh := futureAverage_coherence μ k hk x hi
  have hres := futureAverage_resampling_bound μ hF hq.le hRes k hk x hi
  have hm : Measurable f := (futureAverage_measurable μ hF (k + 1)).comp
    ((coordinateResampling_measurable i).comp (show Measurable (fun z : E i => (x, z)) from
      measurable_const.prodMk measurable_id))
  have hcenter := resampling_centered_exponentialMoment (μ i) hm hcoh.1 hq.le hres.1
  rw [hcoh.2] at hcenter
  have hdiff : Integrable (fun z => f z - futureAverage μ F k x) (μ i) := hcoh.1.sub (integrable_const _)
  have hzero : (∫ z, f z - futureAverage μ F k x ∂μ i) = 0 := by
    rw [integral_sub hcoh.1 (integrable_const _), hcoh.2]
    simp
  exact local_mgf_bound_of_exponentialMoment (μ i) (hm.sub measurable_const) hdiff hzero hq hK
    hcenter.1 (hcenter.2.trans hres.2) ht

theorem finite_product_local_mgf_of_resampling (μ : (i : Fin N) → Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    (hFib : ∀ k x, Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ))
    {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => Real.exp (q *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|)) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, Real.exp (q *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|) ∂(μ i).prod (μ i)) ≤ K)
    {t : ℝ} (ht : |t| ≤ q / 2) :
    Integrable (fun x => Real.exp (t * (F x - ∫ y, F y ∂Measure.pi μ))) (Measure.pi μ) ∧
      mgf (fun x => F x - ∫ y, F y ∂Measure.pi μ) (Measure.pi μ) t ≤
        Real.exp ((N : ℝ) * (8 * K / q ^ 2) * t ^ 2) := by
  let m := ∫ y, F y ∂Measure.pi μ
  let M : ℕ → ((i : Fin N) → E i) → ℝ := fun k x => futureAverage μ F k x - m
  have hM : ∀ k, Measurable (M k) := fun k => (futureAverage_measurable μ hF k).sub measurable_const
  have hzero : ∀ x, M 0 x = 0 := by intro x; simp only [M, futureAverage_zero, m, sub_self]
  have hstep : ∀ i : Fin N, ∀ᵐ x ∂Measure.pi μ,
      Integrable (fun z => Real.exp (t * (M (i + 1) (Function.update x i z) - M i x))) (μ i) ∧
      (∫ z, Real.exp (t * (M (i + 1) (Function.update x i z) - M i x)) ∂μ i) ≤
        Real.exp ((8 * K / q ^ 2) * t ^ 2) := by
    intro i
    apply ae_of_all
    intro x
    have hh := futureAverage_conditional_mgf μ hF hq hK hRes i.val i.isLt x (hFib i.val x) ht
    have he (z : E i) : M (i + 1) (Function.update x i z) - M i x =
        futureAverage μ F (i + 1) (Function.update x i z) - futureAverage μ F i x := by dsimp [M]; ring
    simpa only [he] using! hh
  have hh := resampling_mgf_iteration (Measure.pi μ) N μ
    (fun i p => Function.update p.1 i p.2) (coordinateResampling_measurePreserving μ) M hM hzero hstep
  have hlast : M N = (fun x => F x - ∫ y, F y ∂Measure.pi μ) := by
    funext x
    simp only [M, futureAverage_all, m]
  rwa [hlast] at hh

end EllipticLaw
