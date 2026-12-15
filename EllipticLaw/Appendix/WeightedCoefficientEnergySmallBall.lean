module

public import EllipticLaw.Appendix.WeightedPowerMomentSmallBall

/-! # Independent sums normalized by a possibly vanishing block coefficient energy -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem sum_subtype_of_zero_off {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) (hf : ∀ i, ¬p i → f i = 0) :
    (∑ i : {i // p i}, f i.1) = ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.filter p, f i := (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ i, if p i then f i else 0 := Finset.sum_filter _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi,hf i hi]

theorem weighted_coefficient_energy_powerSmallBall {C V α : ℝ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hα : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ι → Ω → ℝ)
      (hq : ∀ i, Measurable (q i)) (hi : iIndepFun q μ) (e : ι → ℝ),
      (∀ i, 0 ≤ e i) → (∀ i, e i = 0 → ∀ ω, q i ω = 0) →
      (∀ i, Integrable (fun ω => q i ω^2) μ) →
      (∀ i, (∫ ω, q i ω^2 ∂μ) ≤ V*e i) →
      (∀ i, 0 < e i → ∀ z : ℂ,
        HasPowerSmallBall μ (fun ω => (q i ω:ℂ)/(Real.sqrt (e i):ℂ)-z) C α) →
      0 < ∑ i, e i → ∀ z : ℂ,
        HasPowerSmallBall μ
          (fun ω => ((∑ i, q i ω:ℝ):ℂ)/(Real.sqrt (∑ i, e i):ℂ)-z) A (α/(1+α)) := by
  classical
  obtain ⟨A,hA,hweighted⟩ := weighted_powerSmallBall_of_block_bounds hC hV hα
  refine ⟨A,hA,?_⟩
  intro ι Ω _ _ μ _ q hq hi e he hzero hqi hqm hSB hE z
  let I := {i : ι // 0 < e i}
  let B := Real.sqrt (∑ i, e i)
  have hB : 0 < B := Real.sqrt_pos.mpr hE
  have hB2 : B^2 = ∑ i, e i := Real.sq_sqrt hE.le
  let X : I → Ω → ℝ := fun i ω => q i.1 ω/Real.sqrt (e i.1)
  let w : I → ℝ := fun i => Real.sqrt (e i.1)/B
  have hroot : ∀ i : I, 0 < Real.sqrt (e i.1) := fun i => Real.sqrt_pos.mpr i.property
  have hX : ∀ i, Measurable (X i) := fun i => (hq i.1).div_const _
  have hSub : iIndepFun (fun i : I => q i.1) μ :=
    iIndepFun.precomp Subtype.val_injective hi
  have hIX : iIndepFun X μ := hSub.comp (fun i t => t/Real.sqrt (e i.1)) (fun _ => by fun_prop)
  have hsq : ∀ (i : I) ω, X i ω^2 = q i.1 ω^2/e i.1 := by
    intro i ω
    dsimp only [X]
    rw [div_pow,Real.sq_sqrt (he i.1)]
  have hXi : ∀ i, Integrable (fun ω => X i ω^2) μ := by
    intro i
    have hh := (hqi i.1).div_const (e i.1)
    simpa only [hsq] using hh
  have hXm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ V := by
    intro i
    simp_rw [hsq]
    rw [integral_div]
    exact (div_le_iff₀ i.property).mpr (hqm i.1)
  have hS : ∀ i t, HasPowerSmallBall μ (fun ω => (X i ω:ℂ)-t) C α := by
    intro i t
    simpa only [X,Complex.ofReal_div] using hSB i.1 i.property t
  have he0 : ∀ i, ¬0 < e i → e i = 0 := fun i hn => le_antisymm (le_of_not_gt hn) (he i)
  have hSumE : (∑ i : I, e i.1) = ∑ i, e i := sum_subtype_of_zero_off _ e he0
  have hw : ∑ i, w i^2 = 1 := by
    simp only [w,div_pow,Real.sq_sqrt (he _),hB2,← Finset.sum_div]
    rw [hSumE,div_self hE.ne']
  have hh := hweighted μ X hX hIX hXi hXm hS w hw z
  have heval : ∀ ω, (∑ i : I, w i*X i ω) = (∑ i, q i ω)/B := by
    intro ω
    calc
      _ = ∑ i : I, q i.1 ω/B := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [w,X]
        field_simp [(hroot i).ne',hB.ne']
      _ = (∑ i : I, q i.1 ω)/B := (Finset.sum_div _ _ _).symm
      _ = _ := by rw [sum_subtype_of_zero_off (fun i => 0 < e i) (fun i => q i ω)
        (fun i hn => hzero i (he0 i hn) ω)]
  simpa only [heval,Complex.ofReal_div] using hh

end EllipticLaw
