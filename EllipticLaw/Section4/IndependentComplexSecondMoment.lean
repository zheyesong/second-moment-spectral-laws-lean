module

public import EllipticLaw.Section4.RowLinearDini
public import EllipticLaw.Appendix.OrthogonalDecomposition
public import Mathlib.Probability.Independence.Integration

/-! # Exact second moments of centered independent complex linear forms -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem independent_centered_complex_sum_secondMoment {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℂ) (hX : ∀ j, MemLp (X j) 2 μ) (hXm : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hcenter : ∀ j, (∫ x, X j x ∂μ) = 0) (b : ι → ℂ) :
    (∫ x, ‖∑ j, b j * X j x‖ ^ 2 ∂μ) = ∑ j, ‖b j‖ ^ 2 * ∫ x, ‖X j x‖ ^ 2 ∂μ := by
  let T : ι → Ω → ℂ := fun j x => b j * X j x
  have hT (j : ι) : MemLp (T j) 2 μ := (hX j).const_mul _
  have hzero (j : ι) : (∫ x, T j x ∂μ) = 0 := by
    change (∫ x, b j * X j x ∂μ) = 0
    rw [integral_const_mul, hcenter, mul_zero]
  have horth (i j : ι) (hij : i ≠ j) : (∫ x, T i x * conj (T j x) ∂μ) = 0 := by
    have hh : IndepFun (T i) (fun x => conj (T j x)) μ :=
      (hind.indepFun hij).comp
        (by fun_prop : Measurable (fun z : ℂ => b i * z))
        (by fun_prop : Measurable (fun z : ℂ => conj (b j * z)))
    have hconj : AEStronglyMeasurable (fun x => conj (T j x)) μ := by
      apply Measurable.aestronglyMeasurable
      change Measurable (fun x => conj (b j * X j x))
      fun_prop
    rw [hh.integral_fun_mul_eq_mul_integral (hT i).aestronglyMeasurable hconj, hzero, zero_mul]
  have hh := orthogonal_sum_second_moment μ T (fun i j => complex_gram_integrable (hT i) (hT j)) horth
  change (∫ x, ‖∑ j, b j * X j x‖ ^ 2 ∂μ) = _ at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ x, ‖b j * X j x‖ ^ 2 ∂μ) = _
  simp only [norm_mul, mul_pow]
  exact integral_const_mul _ _

theorem independent_copy_linear_secondMoment {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω → ℂ} (hF : MemLp F 2 μ) (hFm : Measurable F) (hcenter : (∫ x, F x ∂μ) = 0) (b : ι → ℂ) :
    (∫ x : ι → Ω, ‖∑ j, b j * F (x j)‖ ^ 2 ∂(Measure.pi (fun _ : ι => μ))) =
      (∑ j, ‖b j‖ ^ 2) * ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have hM (j : ι) : MemLp (fun x : ι → Ω => F (x j)) 2 (Measure.pi (fun _ : ι => μ)) :=
    hF.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) j)
  have hC (j : ι) : (∫ x : ι → Ω, F (x j) ∂(Measure.pi (fun _ : ι => μ))) = 0 := by
    rw [integral_comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) j) hF.aestronglyMeasurable]
    exact hcenter
  rw [independent_centered_complex_sum_secondMoment _ _ hM
    (fun j => hFm.comp (measurable_pi_apply j)) (iIndepFun_pi (fun _ => hFm.aemeasurable)) hC]
  simp_rw [integral_comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) _)
    (memLp_norm_square_integrable hF).aestronglyMeasurable]
  exact (Finset.sum_mul _ _ _).symm

theorem rowLinearForm_memLp {ι : Type*} [Fintype ι] (L : CenteredUnitLaw) (b : ι → ℂ) :
    MemLp (rowLinearForm b) 2 (rowMeasure L ι) := by
  have hM (j : ι) : MemLp (fun x : ι → ℂ => x j) 2 (rowMeasure L ι) :=
    L.memLp.comp_measurePreserving (measurePreserving_eval (fun _ : ι => L.law) j)
  exact memLp_finsetSum Finset.univ (fun j _ => (hM j).const_mul (b j))

end EllipticLaw.Section4
