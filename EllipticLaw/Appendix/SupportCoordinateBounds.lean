module

public import EllipticLaw.Appendix.CoupledLocalErrors

/-! # Appendix A.4: faithful support coordinates controlled by the ambient labels -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.coordinateReconstruction (P : PairLaw) : (ℂ × ℂ) →L[ℝ] Coordinates P.dim :=
  (P.U.prod P.V).leftInverse.toContinuousLinearMap

def PairLaw.coordinateControl (P : PairLaw) : ℝ := ‖P.coordinateReconstruction‖ ^ 2

def DiagonalLaw.coordinateReconstruction (D : DiagonalLaw) : ℂ →L[ℝ] Coordinates D.dim :=
  D.label.leftInverse.toContinuousLinearMap

def DiagonalLaw.coordinateControl (D : DiagonalLaw) : ℝ := ‖D.coordinateReconstruction‖ ^ 2

theorem PairLaw.coordinateControl_nonneg (P : PairLaw) : 0 ≤ P.coordinateControl := sq_nonneg _

theorem DiagonalLaw.coordinateControl_nonneg (D : DiagonalLaw) : 0 ≤ D.coordinateControl := sq_nonneg _

theorem PairLaw.coordinateReconstruction_apply (P : PairLaw) (x : Coordinates P.dim) :
    P.coordinateReconstruction (P.U x, P.V x) = x :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr P.faithful) x

theorem DiagonalLaw.coordinateReconstruction_apply (D : DiagonalLaw) (x : Coordinates D.dim) :
    D.coordinateReconstruction (D.label x) = x :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr D.faithful) x

theorem complex_prod_norm_sq_le (z w : ℂ) : ‖(z, w)‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [Prod.norm_mk]
  rcases le_total ‖z‖ ‖w‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg ‖z‖]
  · rw [max_eq_left h]
    linarith [sq_nonneg ‖w‖]

theorem PairLaw.coordinate_norm_sq_bound (P : PairLaw) (x : Coordinates P.dim) :
    ‖x‖ ^ 2 ≤ P.coordinateControl * (‖P.U x‖ ^ 2 + ‖P.V x‖ ^ 2) := by
  have hn := P.coordinateReconstruction.le_opNorm (P.U x, P.V x)
  rw [P.coordinateReconstruction_apply] at hn
  have hs : ‖x‖ ^ 2 ≤ P.coordinateControl * ‖(P.U x, P.V x)‖ ^ 2 := by
    simpa only [mul_pow, coordinateControl] using pow_le_pow_left₀ (norm_nonneg x) hn 2
  exact hs.trans (mul_le_mul_of_nonneg_left (complex_prod_norm_sq_le _ _) P.coordinateControl_nonneg)

theorem DiagonalLaw.coordinate_norm_sq_bound (D : DiagonalLaw) (x : Coordinates D.dim) :
    ‖x‖ ^ 2 ≤ D.coordinateControl * ‖D.label x‖ ^ 2 := by
  have hn := D.coordinateReconstruction.le_opNorm (D.label x)
  rw [D.coordinateReconstruction_apply] at hn
  simpa only [mul_pow, coordinateControl] using pow_le_pow_left₀ (norm_nonneg x) hn 2

theorem PairLaw.coordinate_difference_sq_bound (P : PairLaw) (x y : Coordinates P.dim) :
    ‖x - y‖ ^ 2 ≤ P.coordinateControl * (‖P.U x - P.U y‖ ^ 2 + ‖P.V x - P.V y‖ ^ 2) := by
  simpa only [map_sub] using P.coordinate_norm_sq_bound (x - y)

theorem DiagonalLaw.coordinate_difference_sq_bound (D : DiagonalLaw) (x y : Coordinates D.dim) :
    ‖x - y‖ ^ 2 ≤ D.coordinateControl * ‖D.label x - D.label y‖ ^ 2 := by
  simpa only [map_sub] using D.coordinate_norm_sq_bound (x - y)

theorem PairLaw.coordinate_secondMoment_bound (P : PairLaw) (μ : Measure (Coordinates P.dim))
    (hμ : MemLp (fun x : Coordinates P.dim => x) 2 μ)
    (hU : (∫ x, ‖P.U x‖ ^ 2 ∂μ) = 1) (hV : (∫ x, ‖P.V x‖ ^ 2 ∂μ) = 1) :
    (∫ x, ‖x‖ ^ 2 ∂μ) ≤ 2 * P.coordinateControl := by
  have hUsq : Integrable (fun x => ‖P.U x‖ ^ 2) μ :=
    memLp_norm_square_integrable (hμ.continuousLinearMap_comp P.U.toContinuousLinearMap)
  have hVsq : Integrable (fun x => ‖P.V x‖ ^ 2) μ :=
    memLp_norm_square_integrable (hμ.continuousLinearMap_comp P.V.toContinuousLinearMap)
  have h := integral_mono (memLp_norm_square_integrable hμ)
    ((hUsq.add hVsq).const_mul P.coordinateControl) P.coordinate_norm_sq_bound
  rw [integral_const_mul, integral_add' hUsq hVsq, hU, hV] at h
  nlinarith

theorem DiagonalLaw.coordinate_secondMoment_bound (D : DiagonalLaw) (μ : Measure (Coordinates D.dim))
    (hμ : MemLp (fun x : Coordinates D.dim => x) 2 μ)
    (hζ : (∫ x, ‖D.label x‖ ^ 2 ∂μ) = 1) :
    (∫ x, ‖x‖ ^ 2 ∂μ) ≤ D.coordinateControl := by
  have hζsq : Integrable (fun x => ‖D.label x‖ ^ 2) μ :=
    memLp_norm_square_integrable (hμ.continuousLinearMap_comp D.label.toContinuousLinearMap)
  have h := integral_mono (memLp_norm_square_integrable hμ)
    (hζsq.const_mul D.coordinateControl) D.coordinate_norm_sq_bound
  rw [integral_const_mul, hζ, mul_one] at h
  exact h

end EllipticLaw
