module

public import EllipticLaw.Appendix.CoordinateDerivatives

/-! # All C1 functions have the coordinate derivatives used in the cube inequality -/

@[expose] public section

noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def frechetCoordinateDerivatives {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ := fderiv ℝ f x (Pi.single i 1)

theorem frechetCoordinateDerivatives_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin n) : Continuous (frechetCoordinateDerivatives f i) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contDiff_hasCoordinateDerivatives {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) : HasCoordinateDerivatives f (frechetCoordinateDerivatives f) := by
  intro x i
  have hdiff := hf.differentiable (by norm_num)
  have hh := (hdiff (Function.update x i (x i))).hasFDerivAt.comp (x i) (hasFDerivAt_update x (x i))
  have hvec : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ)) : ℝ →L[ℝ] (Fin n → ℝ)) (1 : ℝ) = Pi.single i (1 : ℝ) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hd := hh.hasDerivAt
  simpa only [Function.update_eq_self, ContinuousLinearMap.comp_apply, hvec,
    Function.comp_def, frechetCoordinateDerivatives] using hd

end EllipticLaw
