module

public import EllipticLaw.Appendix.UpperHalfPlaneEquicontinuity

/-! # Analytic continuation of the actual expected resolvent limit -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem reciprocal_normal_family_limit (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ F positiveImaginaryDomain ∧
      TendstoLocallyUniformlyOn (fun n => normalizedMeanReciprocalBlock P D (S.S n) z) F atTop
        positiveImaginaryDomain ∧
      (∀ η : ℝ, 4 < η → F ((η:ℂ)*Complex.I)=
        dysonReferenceBlock (ellipticDysonV P.rho z η) (ellipticDysonB P.rho z η)) := by
  let L := fun ξ : ℂ => dysonReferenceBlock (ellipticDysonV P.rho z ξ.im) (ellipticDysonB P.rho z ξ.im)
  obtain ⟨F,hFa,hFl,hFA⟩ := holomorphic_normal_family_limit positiveImaginaryDomain_isOpen
    largeImaginaryAxis_subset (fun n => normalizedMeanReciprocalBlock P D (S.S n) z)
    (fun n ξ hξ => (normalizedMeanReciprocalBlock_differentiableAt P D (S.S n) z hξ).differentiableWithinAt)
    (normalizedMeanReciprocalBlock_equicontinuous P D S z)
    (fun ξ => 2/ξ.val.im)
    (fun n ξ => normalizedMeanReciprocalBlock_norm_le P D (Nat.succ_pos n) (S.S n) z ξ.property)
    L (by
      intro ξ hξ
      have he : ξ=(ξ.im:ℂ)*Complex.I := by
        apply Complex.ext
        · simpa only [Complex.mul_I_re,Complex.ofReal_im,neg_zero] using hξ.1
        · simp
      have hh := normalizedMeanReciprocalBlock_large_height_tendsto P D hτ hP hD hLP hLD S z hM hu hv hξ.2
      rw [← he] at hh
      exact hh)
    (fun f g hf hg he => largeImaginaryAxis_analytic_uniqueness f g hf hg he)
  refine ⟨F,hFa,hFl,?_⟩
  intro η hη
  have haxis : (η:ℂ)*Complex.I ∈ largeImaginaryAxis := by
    constructor
    · simp
    · simpa using! hη
  simpa only [L,Complex.mul_I_im,Complex.ofReal_re] using! hFA _ haxis

def matrixDysonDefect (τ z : ℂ) (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ξ : ℂ) :=
  F ξ*(spectralShiftBlock z-ξ • 1-ellipticCovarianceMap τ (F ξ))-1

theorem matrixDysonDefect_differentiableOn (τ z : ℂ) (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hF : DifferentiableOn ℂ F positiveImaginaryDomain) :
    DifferentiableOn ℂ (matrixDysonDefect τ z F) positiveImaginaryDomain := by
  intro ξ hξ
  have hFx := hF.differentiableAt (positiveImaginaryDomain_isOpen.mem_nhds hξ)
  have hΓ := (ellipticCovarianceLinear τ).toContinuousLinearMap.differentiableAt.comp ξ hFx
  have hs : DifferentiableAt ℂ (fun ζ : ℂ => spectralShiftBlock z-ζ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ξ :=
    (differentiableAt_const (spectralShiftBlock z)).sub (differentiableAt_id.smul_const _)
  exact ((hFx.mul (hs.sub hΓ)).sub_const 1).differentiableWithinAt

theorem reciprocal_analytic_limit_dyson (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M) :
    ∃ F : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ F positiveImaginaryDomain ∧
      TendstoLocallyUniformlyOn (fun n => normalizedMeanReciprocalBlock P D (S.S n) z) F atTop
        positiveImaginaryDomain ∧
      (∀ ξ ∈ positiveImaginaryDomain,
        F ξ*(spectralShiftBlock z-ξ • 1-ellipticCovarianceMap P.tau (F ξ))=1) := by
  obtain ⟨F,hFa,hFl,hFlarge⟩ := reciprocal_normal_family_limit P D hτ hP hD hLP hLD S z hM hu hv
  have hdef (η : ℝ) (hη : 4 < η) : matrixDysonDefect P.tau z F ((η:ℂ)*Complex.I)=0 := by
    have hη0 : 0 < η := by linarith
    let s := ellipticDysonSolution (norm_nonneg P.tau) P.tau_lt_one hη0 z
    unfold matrixDysonDefect
    rw [hFlarge η hη,hτ]
    exact sub_eq_zero.mpr s.matrix_left_inverse
  have hzero := largeImaginaryAxis_analytic_uniqueness (matrixDysonDefect P.tau z F) (fun _ => 0)
    (matrixDysonDefect_differentiableOn P.tau z F hFa) (differentiableOn_const 0) (by
      intro ξ hξ
      have he : ξ=(ξ.im:ℂ)*Complex.I := by
        apply Complex.ext
        · simpa only [Complex.mul_I_re,Complex.ofReal_im,neg_zero] using hξ.1
        · simp
      rw [he]
      exact hdef ξ.im hξ.2)
  refine ⟨F,hFa,hFl,?_⟩
  intro ξ hξ
  exact sub_eq_zero.mp (hzero hξ)

end EllipticLaw
