module

public import EllipticLaw.Appendix.FiniteMatrixDysonContraction
public import EllipticLaw.Appendix.EllipticDysonMatrix
public import EllipticLaw.GaussianReduction

/-! # Expected reciprocal Dyson convergence at large positive heights -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ComplexConjugate Topology Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem large_height_contraction_factor {η : ℝ} (hη : 4 < η) : 2*(2/η)^2 < 1 := by
  have hpos : 0 < η := by linarith
  rw [show 2*(2/η)^2=8/η^2 by ring]
  apply (div_lt_one (sq_pos_of_pos hpos)).mpr
  nlinarith

theorem reciprocal_vertexBlock_large_height_bound (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {η : ℝ} (hη : 4 < η) (i : Fin n) :
    ‖vertexBlock (meanReciprocalResolvent P D S z ((η:ℂ)*Complex.I)) i i-
      dysonReferenceBlock (ellipticDysonV P.rho z η) (ellipticDysonB P.rho z η)‖ ≤
      (2/η)*(2*reciprocalDysonError P D CP CD M ε ((η:ℂ)*Complex.I))/(1-2*(2/η)^2) := by
  have hη0 : 0 < η := by linarith
  have hξ : 0 < (((η:ℂ)*Complex.I).im) := by simpa using! hη0
  let s := ellipticDysonSolution (norm_nonneg P.tau) P.tau_lt_one hη0 z
  let m := fun j => vertexBlock (meanReciprocalResolvent P D S z ((η:ℂ)*Complex.I)) j j
  let R := dysonReferenceBlock s.v s.b
  have hR : ‖R‖ ≤ 2/η := by
    exact (s.matrix_norm_le hη0).trans (div_le_div_of_nonneg_right (by norm_num) hη0.le)
  have hm (j : Fin n) : ‖m j‖ ≤ 2/η := by
    simpa using! vertexBlock_mean_norm_le P D S z hξ j
  have hroot : R*(spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-ellipticCovarianceMap P.tau R)=1 := by
    rw [hτ]
    exact s.matrix_left_inverse
  have herr (j : Fin n) : ‖((spectralShiftBlock z-((η:ℂ)*Complex.I) • 1)-
      (∑ k, (S j k:ℂ) • ellipticCovarianceMap P.tau (m k)))*m j-1‖ ≤
        2*reciprocalDysonError P D CP CD M ε ((η:ℂ)*Complex.I) :=
    reciprocal_profileDysonResidual_norm_le P D hP hD hLP hLD S hS hε hb z hM hu hv hξ j
  have hh := finite_matrix_dyson_contraction hS m R z ((η:ℂ)*Complex.I) P.tau
    P.tau_lt_one.le (show 0 ≤ 2/η by positivity)
    (mul_nonneg (by norm_num) (reciprocalDysonError_nonneg P D CP CD hM hε hξ))
    hR hm hroot herr (large_height_contraction_factor hη) i
  exact hh

theorem reciprocal_vertexBlock_large_height_tendsto (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {η : ℝ} (hη : 4 < η) (i : (n : ℕ) → Fin (n+1)) :
    Tendsto (fun n => vertexBlock
      (meanReciprocalResolvent P D (S.S n) z ((η:ℂ)*Complex.I)) (i n) (i n)) atTop
      (nhds (dysonReferenceBlock (ellipticDysonV P.rho z η) (ellipticDysonB P.rho z η))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => reciprocal_vertexBlock_large_height_bound P D hτ hP hD hLP hLD
      (S.S n) (S.stochastic n) (S.epsilon_nonneg n) (S.entry_le n) z hM hu hv hη (i n))
  have hh := ((reciprocalDysonError_tendsto_zero P D CP CD M ((η:ℂ)*Complex.I) S.vanishing).const_mul 2).const_mul (2/η)
  have hh' := hh.div_const (1-2*(2/η)^2)
  simpa using! hh'

end EllipticLaw
