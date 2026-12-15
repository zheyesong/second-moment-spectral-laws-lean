module

public import EllipticLaw.Appendix.UniformCubeLogSobolev

/-! # Appendix A.5: the standard C1 Euclidean logarithmic Sobolev inequality -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- The coefficient includes the conventional factor two: entropy of `f^2` is bounded by
`C` times the expected squared Euclidean gradient norm. -/
def HasLogSobolev {d : ℕ} (μ : Measure (Coordinates d)) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ f : Coordinates d → ℝ, ContDiff ℝ 1 f →
    functionalEntropy μ (fun x => f x ^ 2) ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ

theorem uniformCube_logSobolev (n : ℕ) {R : ℝ} (hR : 0 < R) :
    HasLogSobolev (uniformCube n R) (16 * R ^ 2) := by
  refine ⟨by positivity, ?_⟩
  intro f hf
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let T := e.symm.toContinuousLinearMap
  let F : (Fin n → ℝ) → ℝ := fun y => f (T y)
  have hF : ContDiff ℝ 1 F := hf.comp T.contDiff
  have hDf (y : Fin n → ℝ) : fderiv ℝ F y = (fderiv ℝ f (T y)).comp T := by
    exact ((hf.differentiable (by norm_num) (T y)).hasFDerivAt.comp y T.hasFDerivAt).fderiv
  have hVec (i : Fin n) : T (Pi.single i 1) = (EuclideanSpace.basisFun (Fin n) ℝ) i := by
    change WithLp.toLp 2 (Pi.single i 1) = (EuclideanSpace.basisFun (Fin n) ℝ) i
    rw [EuclideanSpace.basisFun_apply]
    rfl
  have hEnergy (y : Fin n → ℝ) : coordinateDerivativeEnergy (frechetCoordinateDerivatives F) y =
      ‖fderiv ℝ f (T y)‖ ^ 2 := by
    simp only [coordinateDerivativeEnergy, frechetCoordinateDerivatives, hDf,
      ContinuousLinearMap.comp_apply, hVec]
    exact ((EuclideanSpace.basisFun (Fin n) ℝ).norm_dual (fderiv ℝ f (T y))).symm
  have hT (x : Coordinates n) : T (WithLp.ofLp x) = x := e.symm_apply_apply x
  have hh := uniformCube_C1_coordinate_logSobolev n hR F hF
  have hfun : (fun x : Coordinates n => F (WithLp.ofLp x) ^ 2) = (fun x => f x ^ 2) := by
    funext x
    dsimp only [F]
    rw [hT]
  rw [hfun] at hh
  have heg : (fun x : Coordinates n => coordinateDerivativeEnergy (frechetCoordinateDerivatives F) (WithLp.ofLp x)) =
      (fun x => ‖fderiv ℝ f x‖ ^ 2) := by
    funext x
    rw [hEnergy, hT]
  rw [heg] at hh
  exact hh

end EllipticLaw
