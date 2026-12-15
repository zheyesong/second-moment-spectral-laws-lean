module

public import EllipticLaw.Appendix.FutureAveragingCoherence
public import EllipticLaw.Appendix.AveragedResampling

/-! # A uniform coordinate-resampling bound passes to every future average -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {E : Fin N → Type*} [∀ i, MeasurableSpace (E i)]

theorem futureAverage_resampling_bound (μ : (i : Fin N) → Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {F : ((i : Fin N) → E i) → ℝ} (hF : Measurable F)
    {q K : ℝ} (hq : 0 ≤ q)
    (hRes : ∀ (i : Fin N) (x : (j : Fin N) → E j),
      Integrable (fun p : E i × E i => Real.exp (q *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|)) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, Real.exp (q *
        |F (Function.update x i p.1) - F (Function.update x i p.2)|) ∂(μ i).prod (μ i)) ≤ K)
    (k : ℕ) (hk : k < N) (x : (j : Fin N) → E j)
    (hi : Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ)) :
    Integrable (fun p : E ⟨k, hk⟩ × E ⟨k, hk⟩ => Real.exp (q *
      |futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.1) -
        futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.2)|))
      ((μ ⟨k, hk⟩).prod (μ ⟨k, hk⟩)) ∧
    (∫ p : E ⟨k, hk⟩ × E ⟨k, hk⟩, Real.exp (q *
      |futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.1) -
        futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ p.2)|)
      ∂(μ ⟨k, hk⟩).prod (μ ⟨k, hk⟩)) ≤ K := by
  let i : Fin N := ⟨k, hk⟩
  let ν := Measure.pi μ
  let G : ((j : Fin N) → E j) → ℝ := fun y => F (fixedPrefix k x y)
  have hpair : Measurable (fun y : (j : Fin N) → E j => (x, y)) := measurable_const.prodMk measurable_id
  have hGm : Measurable G := hF.comp ((fixedPrefix_measurable k).comp hpair)
  let H : E i × ((j : Fin N) → E j) → ℝ := fun p => G (Function.update p.2 i p.1)
  have hHm : Measurable H := hGm.comp ((coordinateResampling_measurable i).comp measurable_swap)
  have hHi : Integrable H ((μ i).prod ν) :=
    ((coordinateResampling_measurePreserving μ i).integrable_comp_of_integrable hi).swap
  have hEval (u : E i) (y : (j : Fin N) → E j) :
      H (u, y) = F (Function.update (fixedPrefix k x y) i u) := by
    dsimp only [H, G]
    rw [fixedPrefix_update_future k x y i le_rfl u]
  let R : (((j : Fin N) → E j) × (E i × E i)) → ℝ := fun p =>
    Real.exp (q * |H (p.2.1, p.1) - H (p.2.2, p.1)|)
  have hRm : Measurable R := by
    have h1 : Measurable (fun p : (((j : Fin N) → E j) × (E i × E i)) => H (p.2.1, p.1)) :=
      hHm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
    have h2 : Measurable (fun p : (((j : Fin N) → E j) × (E i × E i)) => H (p.2.2, p.1)) :=
      hHm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
    exact (measurable_const.mul ((h1.sub h2).abs)).exp
  have hsec (y : (j : Fin N) → E j) :
      Integrable (fun p : E i × E i => R (y, p)) ((μ i).prod (μ i)) ∧
      (∫ p : E i × E i, R (y, p) ∂(μ i).prod (μ i)) ≤ K := by
    simpa only [R, hEval] using! hRes i (fixedPrefix k x y)
  have hnorm (y : (j : Fin N) → E j) :
      (∫ p : E i × E i, ‖R (y, p)‖ ∂(μ i).prod (μ i)) = ∫ p, R (y, p) ∂(μ i).prod (μ i) := by
    congr 1
    funext p
    exact Real.norm_of_nonneg (Real.exp_nonneg _)
  have hinner : Integrable (fun y => ∫ p : E i × E i, ‖R (y, p)‖ ∂(μ i).prod (μ i)) ν := by
    apply (integrable_const K).mono_nonneg (hRm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · exact ae_of_all ν (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    · exact ae_of_all ν (fun y => by rw [hnorm]; exact (hsec y).2)
  have hRi : Integrable R (ν.prod ((μ i).prod (μ i))) :=
    (integrable_prod_iff hRm.aestronglyMeasurable).mpr ⟨ae_of_all ν (fun y => (hsec y).1), hinner⟩
  have htotal : (∫ p, R p ∂ν.prod ((μ i).prod (μ i))) ≤ K := by
    rw [integral_prod R hRi]
    have hh := integral_mono hRi.integral_prod_left (integrable_const K) (fun y => (hsec y).2)
    simpa only [integral_const, probReal_univ, one_smul] using! hh
  have hcontract := averaged_resampling_exponentialMoment (μ i) ν hHm hHi hq hRi.swap
  have hmean (u : E i) : (∫ y, H (u, y) ∂ν) =
      futureAverage μ F (k + 1) (Function.update x i u) := by
    unfold futureAverage
    congr 1
    funext y
    rw [hEval, fixedPrefix_succ_update k hk x y u]
  have hrhs : (∫ p : (E i × E i) × ((j : Fin N) → E j),
      Real.exp (q * |H (p.1.1, p.2) - H (p.1.2, p.2)|) ∂((μ i).prod (μ i)).prod ν) =
      ∫ p, R p ∂ν.prod ((μ i).prod (μ i)) := by
    exact integral_prod_swap R
  rw [hrhs] at hcontract
  simpa only [hmean] using! (And.intro hcontract.1 (hcontract.2.trans htotal))

end EllipticLaw
