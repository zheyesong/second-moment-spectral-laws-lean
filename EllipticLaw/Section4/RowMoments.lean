module

public import EllipticLaw.Section4.EntryLaw
public import Mathlib.Probability.Independence.Integration
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Exact row Gram matrices for independent centered entries -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rowCoordinate_memLp (L : CenteredUnitLaw) (j : ι) :
    MemLp (fun x : ι → ℂ => x j) 2 (rowMeasure L ι) :=
  L.memLp.comp_measurePreserving (measurePreserving_eval (fun _ : ι => L.law) j)

theorem rowCoordinate_mean (L : CenteredUnitLaw) (j : ι) :
    (∫ x : ι → ℂ, x j ∂rowMeasure L ι) = 0 := by
  have hh := integral_comp_measurePreserving (measurePreserving_eval (fun _ : ι => L.law) j)
    (g := fun z : ℂ => z) (by fun_prop)
  simpa only [rowMeasure] using! hh.trans L.centered

theorem rowCoordinate_secondMoment (L : CenteredUnitLaw) (j : ι) :
    (∫ x : ι → ℂ, ‖x j‖ ^ 2 ∂rowMeasure L ι) = 1 := by
  have hh := integral_comp_measurePreserving (measurePreserving_eval (fun _ : ι => L.law) j)
    (g := fun z : ℂ => ‖z‖ ^ 2) (by fun_prop)
  simpa only [rowMeasure] using! hh.trans L.variance

theorem rowCoordinate_gram (L : CenteredUnitLaw) (j k : ι) :
    (∫ x : ι → ℂ, x j * conj (x k) ∂rowMeasure L ι) = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst k
    simp_rw [← norm_sq_as_mul_conj]
    rw [integral_complex_ofReal, rowCoordinate_secondMoment]
    simp
  · have hi : iIndepFun (fun j (x : ι → ℂ) => x j) (rowMeasure L ι) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hh := ((hi.indepFun hjk).comp measurable_id (by fun_prop : Measurable (conj : ℂ → ℂ))).integral_mul_eq_mul_integral
      (by simpa only [Function.comp_def, id_eq] using! (rowCoordinate_memLp L j).aestronglyMeasurable)
      (by simpa only [Function.comp_def] using! (rowCoordinate_memLp L k).star.aestronglyMeasurable)
    change (∫ x : ι → ℂ, x j * conj (x k) ∂rowMeasure L ι) =
      (∫ x : ι → ℂ, x j ∂rowMeasure L ι) * (∫ x : ι → ℂ, conj (x k) ∂rowMeasure L ι) at hh
    rw [rowCoordinate_mean, zero_mul] at hh
    simpa only [hjk, ite_false] using hh

theorem centered_affine_gram_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℂ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hmf : (∫ x, f x ∂μ) = 0) (hmg : (∫ x, g x ∂μ) = 0)
    (a b c d : ℂ) :
    (∫ x, (a - b * f x) * conj (c - d * g x) ∂μ) =
      a * conj c + (b * conj d) * (∫ x, f x * conj (g x) ∂μ) := by
  have hf1 := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg1 := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfg := complex_gram_integrable hf hg
  have hgc : Integrable (fun x => conj (g x)) μ := (complex_memLp_conj hg).integrable (by norm_num)
  have he : (fun x => (a - b * f x) * conj (c - d * g x)) =
      (fun x => a * conj c - (a * conj d) * conj (g x) -
        (b * conj c) * f x + (b * conj d) * (f x * conj (g x))) := by
    funext x
    simp only [map_sub, map_mul]
    ring
  have h1 : Integrable (fun x => a * conj c - (a * conj d) * conj (g x)) μ :=
    (integrable_const _).sub (hgc.const_mul _)
  have h2 : Integrable (fun x => a * conj c - (a * conj d) * conj (g x) - (b * conj c) * f x) μ :=
    h1.sub (hf1.const_mul _)
  have hA := integral_add h2 (hfg.const_mul (b * conj d))
  have hB := integral_sub h1 (hf1.const_mul (b * conj c))
  have hC := integral_sub (integrable_const (a * conj c)) (hgc.const_mul (a * conj d))
  rw [he, hA, hB, hC, integral_const_mul (a * conj d) (fun x => conj (g x)),
    integral_const_mul (b * conj c) f,
    integral_const_mul (b * conj d) (fun x => f x * conj (g x)),
    integral_conj (f := g), hmf, hmg]
  simp

def rowEntry (S : Profile ι) (a : ι → ℂ) (z : ℂ) (i j : ι) (x : ι → ℂ) : ℂ :=
  (if j = i then z - a i else 0) - (Real.sqrt (S i j) : ℂ) * x j

theorem rowEntry_memLp (L : CenteredUnitLaw) (S : Profile ι) (a : ι → ℂ) (z : ℂ) (i j : ι) :
    MemLp (rowEntry S a z i j) 2 (rowMeasure L ι) :=
  (memLp_const _).sub ((rowCoordinate_memLp L j).const_mul _)

theorem rowEntry_gram_integrable (L : CenteredUnitLaw) (S : Profile ι) (a : ι → ℂ)
    (z : ℂ) (i j k : ι) :
    Integrable (fun x => rowEntry S a z i j x * conj (rowEntry S a z i k x)) (rowMeasure L ι) :=
  complex_gram_integrable (rowEntry_memLp L S a z i j) (rowEntry_memLp L S a z i k)

theorem rowEntry_gram (L : CenteredUnitLaw) (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) (z : ℂ) (i j k : ι) :
    (∫ x, rowEntry S a z i j x * conj (rowEntry S a z i k x) ∂rowMeasure L ι) =
      if j = k then ((S i j + if j = i then diagonalActivity a z i else 0 : ℝ) : ℂ) else 0 := by
  have hh := centered_affine_gram_integral (rowMeasure L ι) (fun x => x j) (fun x => x k)
    (rowCoordinate_memLp L j) (rowCoordinate_memLp L k) (rowCoordinate_mean L j) (rowCoordinate_mean L k)
    (if j = i then z - a i else 0) (Real.sqrt (S i j))
    (if k = i then z - a i else 0) (Real.sqrt (S i k))
  change (∫ x, rowEntry S a z i j x * conj (rowEntry S a z i k x) ∂rowMeasure L ι) = _ at hh
  rw [hh, rowCoordinate_gram]
  by_cases hjk : j = k
  · subst k
    have hs : (Real.sqrt (S i j) : ℂ) * (Real.sqrt (S i j) : ℂ) = (S i j : ℂ) := by
      norm_cast
      nlinarith [Real.sq_sqrt (hS i j)]
    by_cases hji : j = i
    · subst j
      simp only [ite_true, Complex.conj_ofReal, mul_one, hs, diagonalActivity,
        ← norm_sq_as_mul_conj, Complex.ofReal_add]
      ring
    · simp [hji, hs]
  · simp only [hjk, ite_false, mul_zero, add_zero]
    by_cases hji : j = i
    · have hki : k ≠ i := by intro h; exact hjk (hji.trans h.symm)
      simp [hji, hki]
    · simp [hji]

theorem shiftedMatrix_apply (S : Profile ι) (a : ι → ℂ) (x : SampleSpace ι) (z : ℂ) (i j : ι) :
    shiftedMatrix a (randomMatrix S x) z i j = rowEntry S a z i j (x i) := by
  by_cases hij : j = i
  · subst j
    simp [shiftedMatrix, rowEntry, randomMatrix, Matrix.scalar]
  · have hne : i ≠ j := Ne.symm hij
    simp [shiftedMatrix, rowEntry, randomMatrix, Matrix.scalar, hij, hne]

end EllipticLaw.Section4
