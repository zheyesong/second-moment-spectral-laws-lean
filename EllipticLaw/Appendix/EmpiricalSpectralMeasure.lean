module

public import EllipticLaw.Model

/-! # Algebraic multiplicity, probability normalization and integration of the empirical spectrum -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def multisetDiracMeasure (s : Multiset ℂ) : Measure ℂ := (s.map (fun z => Measure.dirac z)).sum

theorem multisetDiracMeasure_zero : multisetDiracMeasure 0 = 0 := by simp [multisetDiracMeasure]

theorem multisetDiracMeasure_cons (z : ℂ) (s : Multiset ℂ) :
    multisetDiracMeasure (z ::ₘ s) = Measure.dirac z + multisetDiracMeasure s := by
  simp [multisetDiracMeasure]

theorem multisetDiracMeasure_univ (s : Multiset ℂ) : multisetDiracMeasure s Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetDiracMeasure_zero]
  | @cons z s ih => rw [multisetDiracMeasure_cons]; simp [ih, add_comm]

instance multisetDiracMeasure_finite (s : Multiset ℂ) : IsFiniteMeasure (multisetDiracMeasure s) :=
  ⟨by rw [multisetDiracMeasure_univ]; finiteness⟩

theorem multisetDiracMeasure_integrable (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (multisetDiracMeasure s) := by
  induction s using Multiset.induction_on with
  | empty => rw [multisetDiracMeasure_zero]; exact integrable_zero_measure
  | @cons z s ih =>
    rw [multisetDiracMeasure_cons, integrable_add_measure]
    exact ⟨integrable_dirac (by finiteness), ih⟩

theorem integral_multisetDiracMeasure (s : Multiset ℂ) (f : ℂ → ℝ) :
    (∫ z, f z ∂multisetDiracMeasure s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetDiracMeasure_zero]
  | @cons z s ih =>
    rw [multisetDiracMeasure_cons, integral_add_measure (integrable_dirac (by finiteness))
      (multisetDiracMeasure_integrable s f), integral_dirac, ih]
    simp

theorem matrix_charpoly_roots_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : A.charpoly.roots.card = Fintype.card ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

instance empiricalEigenvalueMeasure_probability {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) : IsProbabilityMeasure (empiricalEigenvalueMeasure A) := by
  constructor
  change ((Fintype.card ι : ℝ≥0∞)⁻¹ • multisetDiracMeasure A.charpoly.roots) Set.univ = 1
  rw [Measure.smul_apply, smul_eq_mul, multisetDiracMeasure_univ, matrix_charpoly_roots_card]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)

theorem empiricalEigenvalueMeasure_integrable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (f : ℂ → ℝ) : Integrable f (empiricalEigenvalueMeasure A) := by
  exact (multisetDiracMeasure_integrable A.charpoly.roots f).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))

theorem integral_empiricalEigenvalueMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (f : ℂ → ℝ) :
    (∫ z, f z ∂empiricalEigenvalueMeasure A) = (A.charpoly.roots.map f).sum / Fintype.card ι := by
  change (∫ z, f z ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • multisetDiracMeasure A.charpoly.roots)) = _
  rw [integral_smul_measure, integral_multisetDiracMeasure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

end EllipticLaw
