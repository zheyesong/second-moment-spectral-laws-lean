module

public import EllipticLaw.Appendix.SpectralLogPotential

/-! # Rotation of determinants and empirical spectral measures, with multiplicities -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem characteristicDeterminant_smul (A : Matrix ι ι ℂ) (c z : ℂ) :
    characteristicDeterminant (c • A) (c * z) =
      c ^ Fintype.card ι * characteristicDeterminant A z := by
  have hm : Matrix.scalar ι (c * z) - c • A = c • (Matrix.scalar ι z - A) := by
    ext i j
    change (if i = j then c * z else 0) - c * A i j =
      c * ((if i = j then z else 0) - A i j)
    by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [characteristicDeterminant, hm, Matrix.det_smul]
  rfl

theorem characteristicDeterminant_norm_rotation (A : Matrix ι ι ℂ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    ‖characteristicDeterminant (c • A) (c * z)‖ = ‖characteristicDeterminant A z‖ := by
  rw [characteristicDeterminant_smul, norm_mul, norm_pow, hc, one_pow, one_mul]

theorem normalizedLogDet_rotation (A : Matrix ι ι ℂ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    normalizedLogDet (c • A) (c * z) = normalizedLogDet A z := by
  rw [normalizedLogDet, characteristicDeterminant_norm_rotation A hc]
  rfl

theorem matrix_charpoly_smul_scaleRoots (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    (c • A).charpoly = A.charpoly.scaleRoots c := by
  apply Polynomial.funext
  intro w
  have he : (c • A).charpoly.eval (c * (w / c)) =
      (A.charpoly.scaleRoots c).eval (c * (w / c)) := by
    rw [Matrix.eval_charpoly, Polynomial.scaleRoots_eval_mul,
      Matrix.charpoly_natDegree_eq_dim, Matrix.eval_charpoly]
    exact characteristicDeterminant_smul A c (w / c)
  simpa only [mul_div_cancel₀ w hc] using! he

theorem matrix_charpoly_roots_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  rw [matrix_charpoly_smul_scaleRoots A hc, Polynomial.roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hc)]

theorem map_multisetDiracMeasure (s : Multiset ℂ) (T : ℂ → ℂ) (hT : Measurable T) :
    Measure.map T (multisetDiracMeasure s) = multisetDiracMeasure (s.map T) := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetDiracMeasure_zero]
  | @cons z s ih =>
    rw [multisetDiracMeasure_cons, Measure.map_add _ _ hT, Measure.map_dirac' hT, ih]
    simp only [Multiset.map_cons, multisetDiracMeasure_cons]

theorem empiricalEigenvalueMeasure_smul (A : Matrix ι ι ℂ) {c : ℂ} (hc : c ≠ 0) :
    empiricalEigenvalueMeasure (c • A) =
      Measure.map (fun z => c * z) (empiricalEigenvalueMeasure A) := by
  change (Fintype.card ι : ℝ≥0∞)⁻¹ • multisetDiracMeasure (c • A).charpoly.roots =
    Measure.map (fun z => c * z) ((Fintype.card ι : ℝ≥0∞)⁻¹ • multisetDiracMeasure A.charpoly.roots)
  rw [matrix_charpoly_roots_smul A hc, Measure.map_smul,
    map_multisetDiracMeasure _ _ (by fun_prop)]
  fun_prop

theorem integral_empiricalEigenvalueMeasure_rotation (A : Matrix ι ι ℂ) [Nonempty ι]
    {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂empiricalEigenvalueMeasure (c • A)) =
      ∫ z, f (c * z) ∂empiricalEigenvalueMeasure A := by
  rw [empiricalEigenvalueMeasure_smul A hc]
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

end EllipticLaw
