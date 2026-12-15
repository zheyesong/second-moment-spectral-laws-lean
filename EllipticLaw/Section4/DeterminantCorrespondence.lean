module

public import EllipticLaw.Section4.GeneralProfileZeroComparison

/-! # Determinant phases give exactly the empirical spectral distribution -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem determinant_phasePolynomial_eq_charpoly (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    phasePolynomial (determinantPhases ι) a Y = (Matrix.diagonal a + Y).charpoly := by
  apply Polynomial.funext
  intro z
  rw [phasePolynomial_eval, determinantPhases_sum, Matrix.eval_charpoly]
  congr 1
  exact sub_sub _ _ _

theorem determinant_zeroMeasure_eq_empirical (a : ι → ℂ) (Y : Matrix ι ι ℂ) :
    zeroMeasure (determinantPhases ι) a Y = empiricalEigenvalueMeasure (Matrix.diagonal a + Y) := by
  unfold zeroMeasure
  rw [determinant_phasePolynomial_eq_charpoly]
  rfl

theorem determinant_zeroProbabilityMeasure_eq_empirical [Nonempty ι] (a : ι → ℂ)
    (Y : Matrix ι ι ℂ) : zeroProbabilityMeasure (determinantPhases ι) a Y =
      empiricalProbabilityMeasure (Matrix.diagonal a + Y) := by
  apply Subtype.ext
  exact determinant_zeroMeasure_eq_empirical a Y

end EllipticLaw.Section4
