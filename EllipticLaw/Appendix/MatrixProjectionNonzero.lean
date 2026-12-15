module

public import EllipticLaw.Appendix.MatrixNegativeMoments

/-! # A nonzero coefficient matrix has nonzero image almost surely -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem matrixCoordinateSquareSum_ae_pos {η : Type*} [Fintype η] {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ]
    {C α : ℝ} (hα : 0 < α)
    (hSB : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)) C α)
    (A : η → Fin d → ℂ) (hA : 0 < matrixRowEnergy A) :
    ∀ᵐ x ∂μ, 0 < matrixCoordinateSquareSum A x := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0 < coefficientEnergy (A i) := by
    by_contra h
    push Not at h
    have hh : matrixRowEnergy A ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  have hs := hSB (normalizedLinearCoefficients (A i)) (normalizedLinearCoefficients_energy _ hi)
  filter_upwards [hs.ae_ne_zero hα] with x hx
  have hnz : coordinateLinearForm (A i) (fun j => x j) ≠ 0 := by
    intro hz
    apply hx
    rw [normalizedLinearCoefficients_form,hz,zero_div]
  have hsum : ‖coordinateLinearForm (A i) (fun j => x j)‖^2 ≤ matrixCoordinateSquareSum A x := by
    change ‖coordinateLinearForm (A i) (fun j => x j)‖^2 ≤ ∑ k, ‖coordinateLinearForm (A k) (fun j => x j)‖^2
    exact Finset.single_le_sum (f := fun k => ‖coordinateLinearForm (A k) (fun j => x j)‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_pos_of_pos (norm_pos_iff.mpr hnz)).trans_le hsum

end EllipticLaw
