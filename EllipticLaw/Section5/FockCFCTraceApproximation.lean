module

public import EllipticLaw.Section5.CFCTraceApproximation

/-! # Contractive CFC trace estimates in the concrete profile matrix algebra -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockNormalizedMatrixTrace_norm_bound (X : FockProfileMatrixAlgebra ι) :
    ‖fockNormalizedMatrixTrace X‖ ≤ ‖X‖ := by
  have h := (fockNormalizedMatrixTrace : FockProfileMatrixAlgebra ι →L[ℂ] ℂ).le_opNorm X
  rwa [fockNormalizedMatrixTrace_norm_one, one_mul] at h

theorem fock_cfc_trace_difference_bound (X : FockProfileMatrixAlgebra ι) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ X)) (hg : ContinuousOn g (spectrum ℝ X))
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x ∈ spectrum ℝ X, |f x - g x| ≤ δ) :
    |(fockNormalizedMatrixTrace (cfc f X)).re - (fockNormalizedMatrixTrace (cfc g X)).re| ≤ δ := by
  have hCFC : ‖cfc (fun x => f x - g x) X‖ ≤ δ := by
    apply norm_cfc_le hδ
    simpa only [Real.norm_eq_abs] using hfg
  calc
    _ = |(fockNormalizedMatrixTrace (cfc (fun x => f x - g x) X)).re| := by
      rw [cfc_sub f g X hf hg, map_sub, Complex.sub_re]
    _ ≤ ‖fockNormalizedMatrixTrace (cfc (fun x => f x - g x) X)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖cfc (fun x => f x - g x) X‖ := fockNormalizedMatrixTrace_norm_bound _
    _ ≤ δ := hCFC

end EllipticLaw.Section5
