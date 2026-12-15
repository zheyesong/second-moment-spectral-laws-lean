module

public import EllipticLaw.Appendix.ReciprocalResolventMean
public import EllipticLaw.Appendix.PairResolventErrors

/-! # Summed independent-pair error in each finite resolvent row -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem profile_sum_errors_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Profile ι} (hS : SymmetricStochastic S) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ i j, S i j ≤ ε) (i : ι) (t : Finset ι) (f : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ j ∈ t, ‖f j‖ ≤ C*S i j*Real.sqrt (S i j)) :
    ‖∑ j ∈ t, f j‖ ≤ C*Real.sqrt ε := by
  calc
    _ ≤ ∑ j ∈ t, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, C*S i j*Real.sqrt (S i j) := Finset.sum_le_sum hf
    _ = C*(∑ j ∈ t, S i j*Real.sqrt (S i j)) := by simp_rw [mul_assoc,Finset.mul_sum]
    _ ≤ C*(∑ j, S i j*Real.sqrt (S i j)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_univ_sum_of_nonneg
      intro j
      exact mul_nonneg (hS.nonneg i j) (Real.sqrt_nonneg _)
    _ ≤ C*Real.sqrt ε := mul_le_mul_of_nonneg_left (profile_row_sqrt_sum_le hS hε hb i) hC

theorem reciprocal_upper_offDiagonal_error (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : SymmetricStochastic S) {ε : ℝ}
    (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) (q : Fin n ⊕ Fin n) :
    ‖∑ j ∈ Finset.univ.erase i,
      ((∫ w, (-reciprocalMatrix P D S w i j)*reciprocalResolvent P D S z ξ w (Sum.inr j) q
        ∂sampleMeasure P D n)+(S i j:ℂ)*(∫ w,
          upperPairResolventKernel P (reciprocalResolvent P D S z ξ w) i j q ∂sampleMeasure P D n))‖ ≤
      (48*M^3/ξ.im^3)*Real.sqrt ε := by
  apply profile_sum_errors_norm_le hS hε hb i (Finset.univ.erase i) _ (by positivity)
  intro j hj
  have hh := reciprocal_upper_pair_integration P D S hS.nonneg hS.symmetric i j
    (Ne.symm (Finset.mem_erase.mp hj).1) z hM hu hv hξ q
  convert! hh using 1 <;> ring

theorem reciprocal_lower_offDiagonal_error (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : SymmetricStochastic S) {ε : ℝ}
    (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {ξ : ℂ} (hξ : 0 < ξ.im) (i : Fin n) (q : Fin n ⊕ Fin n) :
    ‖∑ j ∈ Finset.univ.erase i,
      ((∫ w, (-conj (reciprocalMatrix P D S w j i))*reciprocalResolvent P D S z ξ w (Sum.inl j) q
        ∂sampleMeasure P D n)+(S i j:ℂ)*(∫ w,
          lowerPairResolventKernel P (reciprocalResolvent P D S z ξ w) i j q ∂sampleMeasure P D n))‖ ≤
      (48*M^3/ξ.im^3)*Real.sqrt ε := by
  apply profile_sum_errors_norm_le hS hε hb i (Finset.univ.erase i) _ (by positivity)
  intro j hj
  have hh := reciprocal_lower_pair_integration P D S hS.nonneg hS.symmetric i j
    (Ne.symm (Finset.mem_erase.mp hj).1) z hM hu hv hξ q
  convert! hh using 1 <;> ring

end EllipticLaw
