module

public import EllipticLaw.Appendix.ExponentialTaylorBound

/-! # A local quadratic MGF bound from a centered exponential moment -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem local_mgf_bound_of_exponentialMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ} {q K : ℝ}
    (hY : Measurable Y) (hiY : Integrable Y μ) (hc : (∫ x, Y x ∂μ) = 0)
    (hq : 0 < q) (_hK : 0 ≤ K)
    (hi : Integrable (fun x => Real.exp (q * |Y x|)) μ)
    (hb : (∫ x, Real.exp (q * |Y x|) ∂μ) ≤ K)
    {t : ℝ} (ht : |t| ≤ q / 2) :
    Integrable (fun x => Real.exp (t * Y x)) μ ∧
      mgf Y μ t ≤ Real.exp ((8 * K / q ^ 2) * t ^ 2) := by
  have hdom : ∀ x, Real.exp (t * Y x) ≤ Real.exp (q * |Y x|) := by
    intro x
    apply Real.exp_le_exp.mpr
    calc t * Y x ≤ |t * Y x| := le_abs_self _
         _ = |t| * |Y x| := abs_mul _ _
         _ ≤ q * |Y x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hit : Integrable (fun x => Real.exp (t * Y x)) μ := hi.mono_nonneg
    ((measurable_const.mul hY).exp.aestronglyMeasurable)
    (ae_of_all μ (fun x => Real.exp_nonneg _)) (ae_of_all μ hdom)
  have hright : Integrable (fun x => 1 + t * Y x + (8 * t ^ 2 / q ^ 2) * Real.exp (q * |Y x|)) μ :=
    ((integrable_const 1).add (hiY.const_mul t)).add (hi.const_mul _)
  have hbase : Integrable (fun x => 1 + t * Y x) μ :=
    (integrable_const 1).add (hiY.const_mul t)
  have hh := integral_mono hit hright (fun x => exponential_local_quadratic_bound hq ht (Y x))
  rw [integral_add hbase (hi.const_mul _),
    integral_add (f := fun _ => (1 : ℝ)) (g := fun x => t * Y x)
      (integrable_const 1) (hiY.const_mul t), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, hc, mul_zero, add_zero] at hh
  refine ⟨hit, ?_⟩
  change (∫ x, Real.exp (t * Y x) ∂μ) ≤ _
  calc
    _ ≤ 1 + (8 * t ^ 2 / q ^ 2) * (∫ x, Real.exp (q * |Y x|) ∂μ) := hh
    _ ≤ 1 + (8 * t ^ 2 / q ^ 2) * K := by
      gcongr
    _ = 1 + (8 * K / q ^ 2) * t ^ 2 := by ring
    _ ≤ _ := by linarith [Real.add_one_le_exp ((8 * K / q ^ 2) * t ^ 2)]

end EllipticLaw
