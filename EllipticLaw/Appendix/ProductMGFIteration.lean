module

public import EllipticLaw.Appendix.BernsteinFromLocalMGF
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Iterating conditional MGF estimates on independent product coordinates -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def iidPrefixMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) :
    Measure (Fin n → Ω) := Measure.pi (fun _ => μ)

instance iidPrefixMeasure_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (iidPrefixMeasure μ n) := by unfold iidPrefixMeasure; infer_instance

def iidPrefixCons {Ω : Type*} (n : ℕ) : ((Fin n → Ω) × Ω) → (Fin (n + 1) → Ω) :=
  fun p => Fin.cons p.2 p.1

theorem iidPrefixCons_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (iidPrefixCons n) ((iidPrefixMeasure μ n).prod μ) (iidPrefixMeasure μ (n + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
  have he : MeasurePreserving e (iidPrefixMeasure μ (n + 1)) (μ.prod (iidPrefixMeasure μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hi := (MeasurePreserving.symm e he).comp
    (measurePreserving_swap (μ := iidPrefixMeasure μ n) (ν := μ))
  convert hi using 1
  funext p
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [iidPrefixCons, e, MeasurableEquiv.piFinSuccAbove]

theorem product_conditional_mgf_iteration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : (n : ℕ) → (Fin n → Ω) → ℝ) (hM : ∀ n, Measurable (M n))
    (hzero : ∀ ω, M 0 ω = 0) {v b : ℝ}
    (hstep : ∀ n t, |t| ≤ b → ∀ᵐ ω ∂iidPrefixMeasure μ n,
      Integrable (fun x => Real.exp (t * (M (n + 1) (Fin.cons x ω) - M n ω))) μ ∧
        (∫ x, Real.exp (t * (M (n + 1) (Fin.cons x ω) - M n ω)) ∂μ) ≤ Real.exp (v * t ^ 2))
    (n : ℕ) {t : ℝ} (ht : |t| ≤ b) :
    Integrable (fun ω => Real.exp (t * M n ω)) (iidPrefixMeasure μ n) ∧
      mgf (M n) (iidPrefixMeasure μ n) t ≤ Real.exp ((n : ℝ) * v * t ^ 2) := by
  induction n with
  | zero =>
    simp only [hzero, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul, mgf]
    exact ⟨integrable_const _, by simp⟩
  | succ n ih =>
    let ν := iidPrefixMeasure μ n
    let J : (Fin n → Ω) × Ω → ℝ := fun p => Real.exp (t * M (n + 1) (Fin.cons p.2 p.1))
    have hcons := iidPrefixCons_measurePreserving μ n
    have hJm : Measurable J :=
      (measurable_const.mul ((hM (n + 1)).comp hcons.measurable)).exp
    have hf (ω : Fin n → Ω) (x : Ω) : J (ω, x) =
        Real.exp (t * M n ω) * Real.exp (t * (M (n + 1) (Fin.cons x ω) - M n ω)) := by
      dsimp only [J]
      rw [← Real.exp_add]
      congr 1
      ring
    have hsections : ∀ᵐ ω ∂ν, Integrable (fun x => J (ω, x)) μ := by
      filter_upwards [hstep n t ht] with ω hω
      simp_rw [hf]
      exact hω.1.const_mul _
    have hinner : ∀ᵐ ω ∂ν, (∫ x, J (ω, x) ∂μ) ≤ Real.exp (v * t ^ 2) * Real.exp (t * M n ω) := by
      filter_upwards [hstep n t ht] with ω hω
      simp_rw [hf]
      rw [integral_const_mul]
      simpa only [mul_comm] using!
        mul_le_mul_of_nonneg_left hω.2 (Real.exp_nonneg (t * M n ω))
    have hnorm (ω : Fin n → Ω) : (∫ x, ‖J (ω, x)‖ ∂μ) = ∫ x, J (ω, x) ∂μ := by
      congr 1
      funext x
      exact Real.norm_of_nonneg (Real.exp_nonneg _)
    have hinnerInt : Integrable (fun ω => ∫ x, ‖J (ω, x)‖ ∂μ) ν := by
      apply (ih.1.const_mul (Real.exp (v * t ^ 2))).mono_nonneg
        (hJm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · exact ae_of_all ν (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      · simpa only [hnorm] using! hinner
    have hJi : Integrable J (ν.prod μ) :=
      (integrable_prod_iff hJm.aestronglyMeasurable).mpr ⟨hsections, hinnerInt⟩
    have hFull : Integrable (fun ω => Real.exp (t * M (n + 1) ω)) (iidPrefixMeasure μ (n + 1)) := by
      apply (hcons.integrable_comp ((measurable_const.mul (hM (n + 1))).exp.aestronglyMeasurable)).mp
      exact hJi
    refine ⟨hFull, ?_⟩
    have hIntegral : mgf (M (n + 1)) (iidPrefixMeasure μ (n + 1)) t = ∫ p, J p ∂ν.prod μ := by
      exact (integral_comp_measurePreserving hcons
        ((measurable_const.mul (hM (n + 1))).exp.aestronglyMeasurable)).symm
    rw [hIntegral, integral_prod J hJi]
    have hh := integral_mono_ae hJi.integral_prod_left (ih.1.const_mul (Real.exp (v * t ^ 2))) hinner
    rw [integral_const_mul] at hh
    apply (hh.trans (mul_le_mul_of_nonneg_left ih.2 (Real.exp_nonneg _))).trans_eq
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring

end EllipticLaw
