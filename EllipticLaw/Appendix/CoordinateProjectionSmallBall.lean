module

public import EllipticLaw.Appendix.LinearProjectionSmallBall
public import EllipticLaw.Appendix.StarLogTransport

/-! # Appendix A.3: the linear projection estimate for the actual pair and diagonal support laws -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasPowerSmallBall.mono_constant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C B a : ℝ} (h : HasPowerSmallBall μ f C a) (hCB : C ≤ B) :
    HasPowerSmallBall μ f B a := by
  intro t ht ht1
  exact (h t ht ht1).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg ht.le _)))

theorem coordinate_projection_powerSmallBall_succ {n : ℕ} (hn : n ≤ 3)
    (μ : Measure (Coordinates (n + 1))) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume)
    (hμ : MemLp (fun x : Coordinates (n + 1) => x) 2 μ)
    (a : Fin (n + 1) → ℂ) (ha : coefficientEnergy a = 1) (w : ℂ) :
    HasPowerSmallBall μ (fun x => coordinateLinearForm a (fun i => x i) - w)
      (32 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (2 / 5) := by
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
  have h := linear_projection_powerSmallBall hn ν hdν hmν a ha w
  rw [hmoment] at h
  have hf : Measurable (fun x : Fin (n + 1) → ℝ => coordinateLinearForm a x - w) := by
    unfold coordinateLinearForm
    fun_prop
  exact h.comp_measurePreserving hf (show MeasurePreserving T μ ν from ⟨hT, rfl⟩)

theorem coordinate_projection_powerSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (a : Fin d → ℂ) (ha : coefficientEnergy a = 1) (w : ℂ) :
    HasPowerSmallBall μ (fun x => coordinateLinearForm a (fun i => x i) - w)
      (32 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (2 / 5) := by
  cases d with
  | zero => omega
  | succ n => exact coordinate_projection_powerSmallBall_succ (by omega) μ hD hμ a ha w

theorem PairLaw.linearProjection_smallBall (P : PairLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin P.dim → ℂ, coefficientEnergy a = 1 → ∀ w : ℂ,
      HasPowerSmallBall P.law (fun x => coordinateLinearForm a (fun i => x i) - w) C (2 / 5) := by
  obtain ⟨D, hD⟩ := P.bounded_density
  refine ⟨32 * (D : ℝ) + (∫ x : Coordinates P.dim, ‖x‖ ^ 2 ∂P.law) + 1, ?_, ?_⟩
  · have hh : 0 ≤ ∫ x : Coordinates P.dim, ‖x‖ ^ 2 ∂P.law := integral_nonneg (fun _ => sq_nonneg _)
    positivity
  · intro a ha w
    exact (coordinate_projection_powerSmallBall P.dim_pos P.dim_le_four P.law hD P.memLp_coordinates a ha w).mono_constant (by linarith)

theorem DiagonalLaw.linearProjection_smallBall (D : DiagonalLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin D.dim → ℂ, coefficientEnergy a = 1 → ∀ w : ℂ,
      HasPowerSmallBall D.law (fun x => coordinateLinearForm a (fun i => x i) - w) C (2 / 5) := by
  obtain ⟨B, hB⟩ := D.bounded_density
  refine ⟨32 * (B : ℝ) + (∫ x : Coordinates D.dim, ‖x‖ ^ 2 ∂D.law) + 1, ?_, ?_⟩
  · have hh : 0 ≤ ∫ x : Coordinates D.dim, ‖x‖ ^ 2 ∂D.law := integral_nonneg (fun _ => sq_nonneg _)
    positivity
  · intro a ha w
    exact (coordinate_projection_powerSmallBall D.dim_pos (D.dim_le_two.trans (by decide)) D.law hB D.memLp_coordinates a ha w).mono_constant (by linarith)

end EllipticLaw
