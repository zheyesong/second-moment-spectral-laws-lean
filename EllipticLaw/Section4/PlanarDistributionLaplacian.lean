module

public import EllipticLaw.Section4.SmoothCompactLaplacian
public import Mathlib.Analysis.Distribution.Distribution

/-! # The planar distributional Laplacian from Mathlib's directional derivatives -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff Distributions

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev PlaneDistribution := Distribution (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤
abbrev PlaneTestFunction := TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤

def planeTestDerivative (v : ℂ) (φ : PlaneTestFunction) : PlaneTestFunction :=
  TestFunction.lineDerivCLM ℝ v φ

def planeDistributionDerivative (v : ℂ) (T : PlaneDistribution) : PlaneDistribution :=
  (Distribution.lineDerivCLM v : PlaneDistribution →L[ℝ] PlaneDistribution) T

def planeTestLaplacian (φ : PlaneTestFunction) : PlaneTestFunction :=
  planeTestDerivative 1 (planeTestDerivative 1 φ) +
    planeTestDerivative Complex.I (planeTestDerivative Complex.I φ)

def planarDistributionLaplacian (T : PlaneDistribution) : PlaneDistribution :=
  planeDistributionDerivative 1 (planeDistributionDerivative 1 T) +
    planeDistributionDerivative Complex.I (planeDistributionDerivative Complex.I T)

theorem planeTestDerivative_apply (v : ℂ) (φ : PlaneTestFunction) (x : ℂ) :
    planeTestDerivative v φ x = fderiv ℝ (φ : ℂ → ℝ) x v := by
  unfold planeTestDerivative
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv

theorem planeTestDerivative_coe (v : ℂ) (φ : PlaneTestFunction) :
    (planeTestDerivative v φ : ℂ → ℝ) = fun x => fderiv ℝ (φ : ℂ → ℝ) x v :=
  funext (planeTestDerivative_apply v φ)

theorem planeTestDerivative_twice_apply (v : ℂ) (φ : PlaneTestFunction) (x : ℂ) :
    planeTestDerivative v (planeTestDerivative v φ) x = iteratedFDeriv ℝ 2 (φ : ℂ → ℝ) x ![v, v] := by
  rw [planeTestDerivative_apply, planeTestDerivative_coe]
  have hd : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) x :=
    ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const v), iteratedFDeriv_two_apply]
  simp

theorem planeTestLaplacian_apply (φ : PlaneTestFunction) (x : ℂ) :
    planeTestLaplacian φ x = Laplacian.laplacian (φ : ℂ → ℝ) x := by
  change planeTestDerivative 1 (planeTestDerivative 1 φ) x +
    planeTestDerivative Complex.I (planeTestDerivative Complex.I φ) x = _
  rw [planeTestDerivative_twice_apply, planeTestDerivative_twice_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]

theorem planeDistributionDerivative_apply (v : ℂ) (T : PlaneDistribution) (φ : PlaneTestFunction) :
    planeDistributionDerivative v T φ = -T (planeTestDerivative v φ) := rfl

theorem planarDistributionLaplacian_apply (T : PlaneDistribution) (φ : PlaneTestFunction) :
    planarDistributionLaplacian T φ = T (planeTestLaplacian φ) := by
  change planeDistributionDerivative 1 (planeDistributionDerivative 1 T) φ +
    planeDistributionDerivative Complex.I (planeDistributionDerivative Complex.I T) φ = _
  simp only [planeDistributionDerivative_apply, neg_neg, planeTestLaplacian, map_add]

end EllipticLaw.Section4
