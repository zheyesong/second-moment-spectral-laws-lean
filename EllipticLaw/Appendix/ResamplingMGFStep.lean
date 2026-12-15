module

public import EllipticLaw.Appendix.ProductMGFIteration

/-! # One conditional MGF step along a measure-preserving resampling map -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem resampling_mgf_step {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω × Ξ → Ω} (hT : MeasurePreserving T (μ.prod ν) μ)
    {A B : Ω → ℝ} (hB : Measurable B) {t v : ℝ}
    (hiA : Integrable (fun x => Real.exp (t * A x)) μ)
    (hstep : ∀ᵐ x ∂μ,
      Integrable (fun y => Real.exp (t * (B (T (x, y)) - A x))) ν ∧
      (∫ y, Real.exp (t * (B (T (x, y)) - A x)) ∂ν) ≤ Real.exp (v * t ^ 2)) :
    Integrable (fun x => Real.exp (t * B x)) μ ∧
      mgf B μ t ≤ Real.exp (v * t ^ 2) * mgf A μ t := by
  let J : Ω × Ξ → ℝ := fun p => Real.exp (t * B (T p))
  have hJm : Measurable J := (measurable_const.mul (hB.comp hT.measurable)).exp
  have hf (x : Ω) (y : Ξ) : J (x, y) =
      Real.exp (t * A x) * Real.exp (t * (B (T (x, y)) - A x)) := by
    dsimp only [J]
    rw [← Real.exp_add]
    congr 1
    ring
  have hsections : ∀ᵐ x ∂μ, Integrable (fun y => J (x, y)) ν := by
    filter_upwards [hstep] with x hx
    simp_rw [hf]
    exact hx.1.const_mul _
  have hinner : ∀ᵐ x ∂μ, (∫ y, J (x, y) ∂ν) ≤ Real.exp (v * t ^ 2) * Real.exp (t * A x) := by
    filter_upwards [hstep] with x hx
    simp_rw [hf]
    rw [integral_const_mul]
    simpa only [mul_comm] using! mul_le_mul_of_nonneg_left hx.2 (Real.exp_nonneg (t * A x))
  have hnorm (x : Ω) : (∫ y, ‖J (x, y)‖ ∂ν) = ∫ y, J (x, y) ∂ν := by
    congr 1
    funext y
    exact Real.norm_of_nonneg (Real.exp_nonneg _)
  have hinnerInt : Integrable (fun x => ∫ y, ‖J (x, y)‖ ∂ν) μ := by
    apply (hiA.const_mul (Real.exp (v * t ^ 2))).mono_nonneg
      (hJm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · exact ae_of_all μ (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    · simpa only [hnorm] using! hinner
  have hJi : Integrable J (μ.prod ν) :=
    (integrable_prod_iff hJm.aestronglyMeasurable).mpr ⟨hsections, hinnerInt⟩
  have hBi : Integrable (fun x => Real.exp (t * B x)) μ :=
    (hT.integrable_comp (measurable_const.mul hB).exp.aestronglyMeasurable).mp hJi
  refine ⟨hBi, ?_⟩
  have he : mgf B μ t = ∫ p, J p ∂μ.prod ν :=
    (integral_comp_measurePreserving hT (measurable_const.mul hB).exp.aestronglyMeasurable).symm
  rw [he, integral_prod J hJi]
  have hh := integral_mono_ae hJi.integral_prod_left (hiA.const_mul (Real.exp (v * t ^ 2))) hinner
  rw [integral_const_mul] at hh
  exact hh

theorem resampling_mgf_iteration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    {Ξ : Fin N → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (ν : (i : Fin N) → Measure (Ξ i)) [∀ i, IsProbabilityMeasure (ν i)]
    (T : (i : Fin N) → Ω × Ξ i → Ω)
    (hT : ∀ i, MeasurePreserving (T i) (μ.prod (ν i)) μ)
    (M : ℕ → Ω → ℝ) (hM : ∀ k, Measurable (M k)) (hzero : ∀ x, M 0 x = 0)
    {t v : ℝ}
    (hstep : ∀ i : Fin N, ∀ᵐ x ∂μ,
      Integrable (fun y => Real.exp (t * (M (i + 1) (T i (x, y)) - M i x))) (ν i) ∧
      (∫ y, Real.exp (t * (M (i + 1) (T i (x, y)) - M i x)) ∂ν i) ≤ Real.exp (v * t ^ 2)) :
    Integrable (fun x => Real.exp (t * M N x)) μ ∧
      mgf (M N) μ t ≤ Real.exp ((N : ℝ) * v * t ^ 2) := by
  have hb : ∀ k : ℕ, k ≤ N → Integrable (fun x => Real.exp (t * M k x)) μ ∧
      mgf (M k) μ t ≤ Real.exp ((k : ℝ) * v * t ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [hzero, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul, mgf]
      exact ⟨integrable_const _, by simp⟩
    | succ k ih =>
      intro hk
      let i : Fin N := ⟨k, Nat.lt_of_succ_le hk⟩
      have hp := ih (Nat.le_of_succ_le hk)
      have hs := resampling_mgf_step μ (ν i) (hT i) (hM (k + 1)) hp.1 (hstep i)
      refine ⟨hs.1, (hs.2.trans (mul_le_mul_of_nonneg_left hp.2 (Real.exp_nonneg _))).trans_eq ?_⟩
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
  exact hb N le_rfl

end EllipticLaw
