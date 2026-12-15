module

public import EllipticLaw.Appendix.DiagonalQuadraticSmallBall

/-! # Appendix A.3: diagonal quadratic small balls on actual Euclidean support laws -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinate_diagonalQuadratic_powerSmallBall_succ {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Coordinates (n + 1))) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (hμ : MemLp (fun x : Coordinates (n + 1) => x) 2 μ)
    (h l : Fin (n + 1) → ℂ) (c : ℂ) (henergy : coefficientEnergy h + coefficientEnergy l = 1) :
    HasPowerSmallBall μ (fun x => diagonalQuadraticForm h l c (fun i => x i))
      (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (1 / 6) := by
  let T : Coordinates (n + 1) → (Fin (n + 1) → ℝ) := WithLp.ofLp
  let ν := Measure.map T μ
  have hT : Measurable T := (PiLp.volume_preserving_ofLp (Fin (n + 1))).measurable
  have hdν : ν ≤ (D : ℝ≥0∞) • volume := by
    have hh := Measure.map_mono hD hT
    rw [Measure.map_smul _ hT.aemeasurable, (PiLp.volume_preserving_ofLp (Fin (n + 1))).map_eq] at hh
    exact hh
  have hsq : Measurable (realCoordinateSquareSum (n := n + 1)) := by
    unfold realCoordinateSquareSum
    fun_prop
  have he : (fun x : Coordinates (n + 1) => realCoordinateSquareSum (T x)) = (fun x => ‖x‖ ^ 2) := by
    funext x
    exact (EuclideanSpace.real_norm_sq_eq x).symm
  have hmν : Integrable realCoordinateSquareSum ν := by
    apply (integrable_map_measure hsq.aestronglyMeasurable hT.aemeasurable).mpr
    simpa only [Function.comp_def, he] using memLp_norm_square_integrable hμ
  have hmoment : (∫ x, realCoordinateSquareSum x ∂ν) = ∫ x, ‖x‖ ^ 2 ∂μ := by
    rw [integral_map hT.aemeasurable hsq.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ (fun x => congrFun he x))
  have hSB := diagonal_quadratic_powerSmallBall hn ν hdν hmν h l c henergy
  rw [hmoment] at hSB
  exact hSB.comp_measurePreserving (diagonalQuadraticForm_measurable h l c)
    (show MeasurePreserving T μ ν from ⟨hT, rfl⟩)

theorem coordinate_diagonalQuadratic_powerSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (h l : Fin d → ℂ) (c : ℂ) (henergy : coefficientEnergy h + coefficientEnergy l = 1) :
    HasPowerSmallBall μ (fun x => diagonalQuadraticForm h l c (fun i => x i))
      (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (1 / 6) := by
  cases d with
  | zero => omega
  | succ n => exact coordinate_diagonalQuadratic_powerSmallBall_succ (by omega) μ hD hμ h l c henergy

end EllipticLaw
