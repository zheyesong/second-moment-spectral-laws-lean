module

public import EllipticLaw.Appendix.MatrixProjectionNonzero

/-! # Matrix inverse-moment constants depending only on a projection concentration bound -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_matrix_negativeMoment {C α b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hba : b < α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {d : ℕ} (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ],
      (∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
        HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)) C α) →
      ∀ {η : Type} [Fintype η] (A : η → Fin d → ℂ), 0 < matrixRowEnergy A →
        (∀ᵐ x ∂μ, 0 < matrixCoordinateSquareSum A x) ∧
        Integrable (fun x => matrixCoordinateSquareSum A x ^ (-b/2)) μ ∧
        (∫ x, matrixCoordinateSquareSum A x ^ (-b/2) ∂μ) ≤ K*matrixRowEnergy A ^ (-b/2) := by
  let J := ∫ t : ℝ in Set.Ioi 0, (t+1)^(-α/b)
  have hJ : 0 ≤ J := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact Real.rpow_nonneg (by linarith : 0 ≤ t+1) _
  let K := 1+C*J
  have hK : 1 ≤ K := by dsimp [K]; linarith [mul_nonneg hC hJ]
  refine ⟨K,hK,?_⟩
  intro d μ _ hSB η _ A hA
  have hp : ∀ l : Fin d → ℂ, coefficientEnergy l = 1 →
      (∀ᵐ x ∂μ, coordinateLinearForm l (fun j => x j) ≠ 0) ∧
      Integrable (fun x => ‖coordinateLinearForm l (fun j => x j)‖^(-b)) μ ∧
      (∫ x, ‖coordinateLinearForm l (fun j => x j)‖^(-b) ∂μ) ≤ K := by
    intro l hl
    have hs := hSB l hl
    exact ⟨hs.ae_ne_zero (by linarith),hs.negativeMoment_integrable_bound
      (by unfold coordinateLinearForm; fun_prop) hC hb hba⟩
  exact ⟨matrixCoordinateSquareSum_ae_pos μ (by linarith) hSB A hA,
    matrix_negativeMoment_bound μ A hA hb.le hK hp⟩

end EllipticLaw
