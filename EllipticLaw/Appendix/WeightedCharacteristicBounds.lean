module

public import EllipticLaw.Appendix.FourierConcentration

/-! # Independent weighted sums preserve a common small-frequency Gaussian gap -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem independent_weighted_charFun {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (w : ι → ℝ) (t : ℝ) :
    charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t =
      ∏ i, charFun (μ.map (X i)) (w i * t) := by
  have hw : iIndepFun (fun i ω => w i * X i ω) μ :=
    hi.comp (fun i x => w i * x) (fun _ => by fun_prop)
  have hh := congrFun (hw.charFun_map_fun_sum_eq_prod (fun i => by fun_prop)) t
  simp only [Finset.prod_apply] at hh
  rw [hh]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [smul_eq_mul] using charFun_map_smul_comp (hX i).aemeasurable (w i) t

theorem independent_weighted_gaussian_char_bound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (w : ι → ℝ)
    (hw : ∑ i, (w i)^2 = 1) {c T b t : ℝ}
    (hgap : ∀ i t, |t| ≤ T → ‖charFun (μ.map (X i)) t‖ ≤ Real.exp (-c*t^2))
    (hb : ∀ i, |w i| ≤ b) (ht : |t| * b ≤ T) :
    ‖charFun (μ.map (fun ω => ∑ i, w i * X i ω)) t‖ ≤ Real.exp (-c*t^2) := by
  rw [independent_weighted_charFun μ X hX hi w t, norm_prod]
  calc
    _ ≤ ∏ i, Real.exp (-c*(w i*t)^2) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _
        apply hgap i
        rw [abs_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg t)).trans ht
    _ = Real.exp (∑ i, -c*(w i*t)^2) := (Real.exp_sum _ _).symm
    _ = Real.exp (-c*t^2) := by
      congr 1
      calc
        (∑ i, -c*(w i*t)^2) = (-c*t^2) * ∑ i, (w i)^2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hw,mul_one]

theorem shifted_concentration_of_local_gaussian_char_bound (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hchar : ∀ t : ℝ, |t| ≤ 2*r → ‖charFun μ t‖ ≤ Real.exp (-c*t^2)) (a : ℝ) :
    μ.real {x | |x-a| ≤ r⁻¹} ≤ 2/r * Real.sqrt (Real.pi/c) := by
  let ν := μ.map (fun x => x + (-a))
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hh := concentration_of_local_gaussian_char_bound ν hr hc (fun t ht => by
    dsimp only [ν]
    rw [charFun_map_add_const, norm_mul]
    simp only [real_inner_comm, RCLike.inner_apply, conj_trivial, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hchar t ht)
  have hset : MeasurableSet {x : ℝ | |x| ≤ r⁻¹} := by measurability
  rw [map_measureReal_apply (by fun_prop) hset] at hh
  simpa only [Set.preimage_ofPred_eq, sub_eq_add_neg] using hh

end EllipticLaw
