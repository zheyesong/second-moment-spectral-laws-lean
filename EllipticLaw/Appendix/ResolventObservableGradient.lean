module

public import EllipticLaw.Appendix.HermitianResolventDirections
public import EllipticLaw.Appendix.MatrixGradientComposition

/-! # Dimension-free input gradients for resolvent observables

The Euclidean input energy controls each real or imaginary resolvent entry.
This is the concentration estimate needed for the self-consistent trace limit.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def resolventObservable {d : ℕ} (H : Coordinates d → Matrix ι ι ℂ) (ξ : ℂ)
    (i j : ι) (l : ℂ →L[ℝ] ℝ) : Coordinates d → ℝ :=
  fun x => l (hermitianResolvent (H x) ξ i j)

theorem contDiff_resolventObservable {d : ℕ}
    (H : Coordinates d → Matrix ι ι ℂ) (hH : ContDiff ℝ 1 H)
    (hHerm : ∀ x, (H x).IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    (i j : ι) (l : ℂ →L[ℝ] ℝ) : ContDiff ℝ 1 (resolventObservable H ξ i j l) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hR := (contDiffAt_hermitianResolvent_matrix (H x) (hHerm x) hξ 1).comp x hH.contDiffAt
  have he := (matrixEntryCLM i j).restrictScalars ℝ |>.contDiff.contDiffAt.comp x hR
  have hh := l.contDiff.contDiffAt.comp x he
  simpa only [Function.comp_def,matrixEntryCLM_apply,ContinuousLinearMap.coe_restrictScalars',
    resolventObservable] using! hh

theorem fderiv_resolventObservable_apply {d : ℕ}
    (H : Coordinates d → Matrix ι ι ℂ) (hH : ContDiff ℝ 1 H)
    (hHerm : ∀ x, (H x).IsHermitian) {ξ : ℂ} (hξ : ξ.im ≠ 0)
    (i j : ι) (l : ℂ →L[ℝ] ℝ) (x v : Coordinates d) :
    fderiv ℝ (resolventObservable H ξ i j l) x v =
      l (hermitianResolventDifferential (H x) ξ (fderiv ℝ H x v) i j) := by
  have hR := (hasFDerivAt_hermitianResolvent_matrix (H x) (hHerm x) hξ).restrictScalars ℝ
  have hchain := hR.comp x ((hH.differentiable (by norm_num) x).hasFDerivAt)
  have he := ((matrixEntryCLM i j).restrictScalars ℝ).hasFDerivAt.comp x hchain
  have hh := l.hasFDerivAt.comp x he
  have hd := hh.fderiv
  have hfun : (fun y => l ((matrixEntryCLM i j) (hermitianResolvent (H y) ξ))) =
      resolventObservable H ξ i j l := rfl
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',matrixEntryCLM_apply,resolventObservable] using!
      congrArg (fun L => L v) hd

theorem resolventObservable_input_gradient_bound {d : ℕ}
    (H : Coordinates d → Matrix ι ι ℂ) (hH : ContDiff ℝ 1 H)
    (hHerm : ∀ x, (H x).IsHermitian) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : ι) (l : ℂ →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (x : Coordinates d)
    (hinput : ∀ v : Coordinates d, matrixFrobeniusSq (fderiv ℝ H x v) ≤ K*ε*‖v‖^2) :
    ‖fderiv ℝ (resolventObservable H ξ i j l) x‖^2 ≤ K*ε/ξ.im^4 := by
  apply continuousLinearMap_norm_square_le _ (by positivity)
  intro v
  rw [fderiv_resolventObservable_apply H hH hHerm hξ.ne']
  have hn : ‖l (hermitianResolventDifferential (H x) ξ (fderiv ℝ H x v) i j)‖ ≤
      ‖hermitianResolventDifferential (H x) ξ (fderiv ℝ H x v) i j‖ := by
    have hh := l.le_opNorm (hermitianResolventDifferential (H x) ξ (fderiv ℝ H x v) i j)
    have hm := mul_le_mul_of_nonneg_right hl
      (norm_nonneg (hermitianResolventDifferential (H x) ξ (fderiv ℝ H x v) i j))
    exact hh.trans (by simpa only [one_mul] using hm)
  have hs := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (hermitianResolvent_entry_differential_bound (H x) (fderiv ℝ H x v) (hHerm x) hξ i j)
  have hh := hs.trans (div_le_div_of_nonneg_right (hinput v) (show 0 ≤ ξ.im^4 by positivity))
  exact hh.trans_eq (by ring)

end EllipticLaw
