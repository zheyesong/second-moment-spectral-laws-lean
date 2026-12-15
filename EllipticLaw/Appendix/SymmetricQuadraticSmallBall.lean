module

public import EllipticLaw.Appendix.SymmetricQuadraticCoordinates
public import EllipticLaw.Appendix.CoordinateDiagonalSmallBall

/-! # Appendix A.3: the one-block real quadratic small-ball estimate in dimensions at most four -/

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem symmetric_quadratic_powerSmallBall {d : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (μ : Measure (Coordinates d)) [IsFiniteMeasure μ]
    {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) (hμ : MemLp (fun x : Coordinates d => x) 2 μ)
    (T : Coordinates d →ₗ[ℝ] Coordinates d) (hT : T.IsSymmetric) (v : Coordinates d) (c : ℝ)
    (henergy : operatorQuadraticEnergy T v = 1) :
    HasPowerSmallBall μ (operatorQuadratic T v c)
      (256 * (D : ℝ) + ∫ x, ‖x‖ ^ 2 ∂μ) (1 / 6) := by
  let b := hT.eigenvectorBasis (coordinates_finrank d)
  let lam := hT.eigenvalues (coordinates_finrank d)
  let ν := Measure.map b.repr μ
  have hB : Measurable b.repr := b.measurePreserving_repr.measurable
  have hdν : ν ≤ (D : ℝ≥0∞) • volume := by
    have hh := Measure.map_mono hD hB
    rw [Measure.map_smul _ hB.aemeasurable, b.measurePreserving_repr.map_eq] at hh
    exact hh
  have hν : MemLp (fun x : Coordinates d => x) 2 ν := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id hB.aemeasurable).mpr
    exact hμ.continuousLinearMap_comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hmoment : (∫ x : Coordinates d, ‖x‖ ^ 2 ∂ν) = ∫ x, ‖x‖ ^ 2 ∂μ := by
    rw [integral_map hB.aemeasurable (by fun_prop)]
    simp only [LinearIsometryEquiv.norm_map]
  have hcoeff : coefficientEnergy (fun i => (lam i : ℂ)) + coefficientEnergy (fun i => (b.repr v i : ℂ)) = 1 := by
    simpa only [lam, b] using (operatorQuadratic_eigenbasis_energy T hT v).trans henergy
  have hSB := coordinate_diagonalQuadratic_powerSmallBall hd hd4 ν hdν hν
    (fun i => (lam i : ℂ)) (fun i => (b.repr v i : ℂ)) (c : ℂ) hcoeff
  rw [hmoment] at hSB
  have hf : Measurable (fun y : Coordinates d => diagonalQuadraticForm
      (fun i => (lam i : ℂ)) (fun i => (b.repr v i : ℂ)) (c : ℂ) (fun i => y i)) :=
    (diagonalQuadraticForm_measurable _ _ _).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hPull := hSB.comp_measurePreserving hf (show MeasurePreserving b.repr μ ν from ⟨hB, rfl⟩)
  have he : operatorQuadratic T v c = (fun x : Coordinates d => diagonalQuadraticForm
      (fun i => (lam i : ℂ)) (fun i => (b.repr v i : ℂ)) (c : ℂ) (fun i => b.repr x i)) := by
    funext x
    exact operatorQuadratic_eigenbasis T hT v c x
  rw [← he] at hPull
  exact hPull

end EllipticLaw
