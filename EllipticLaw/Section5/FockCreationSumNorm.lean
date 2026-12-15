module

public import EllipticLaw.Section5.FockCreationSumEnergy

/-! # The creation norm is controlled by its scalar diagonal energy -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem taggedCreationSum_norm_le_sqrt (b : Bool) (B : κ → Matrix ι ι ℂ)
    (d : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, 0 ≤ d i) (hBound : ∀ i, d i ≤ M)
    (hEnergy : (∑ k, (B k).conjTranspose * B k) = Matrix.diagonal (fun i => (d i : ℂ))) :
    ‖taggedCreationSum b B‖ ≤ Real.sqrt M := by
  have hDiag : scalarMatrixTensor (Matrix.diagonal (fun i => (d i : ℂ)))
      (1 : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) =
      CStarMatrix.ofMatrix (Matrix.diagonal (fun i => (d i : ℂ) •
        (1 : CircularFockSpace κ →L[ℂ] CircularFockSpace κ))) := by
    apply CStarMatrix.ext
    intro i j
    by_cases hij : i = j <;> simp [scalarMatrixTensor_apply, Matrix.diagonal_apply, hij]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hNorm : ‖star (taggedCreationSum b B) * taggedCreationSum b B‖ ≤ M := by
    rw [taggedCreationSum_star_mul, hEnergy, hDiag]
    apply cstarDiagonal_norm_le _ hM
    intro i
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd i),
      norm_one, mul_one] using hBound i
  rw [CStarRing.norm_star_mul_self (x := taggedCreationSum b B)] at hNorm
  nlinarith [Real.sq_sqrt hM, Real.sqrt_nonneg M, norm_nonneg (taggedCreationSum b B)]

end EllipticLaw.Section5
