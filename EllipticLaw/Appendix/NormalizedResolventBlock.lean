module

public import EllipticLaw.Appendix.LargeHeightReciprocalDyson
public import EllipticLaw.Appendix.HermitizedTraceBlocks

/-! # Normalized expected two-by-two resolvent blocks -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter
open scoped BigOperators ComplexConjugate Topology Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalizedVertexBlock (G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => (∑ i, G (vertexIndex i a) (vertexIndex i b))/(Fintype.card ι:ℂ)

def normalizedVertexBlockLinear :
    (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := normalizedVertexBlock
  map_add' A B := by
    ext a b
    simp [normalizedVertexBlock,Finset.sum_add_distrib,add_div]
  map_smul' c A := by
    ext a b
    simp [normalizedVertexBlock,← Finset.mul_sum,smul_eq_mul,mul_div_assoc]

theorem complex_finite_average_norm_le [Nonempty ι] (f : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖(∑ i, f i)/(Fintype.card ι:ℂ)‖ ≤ B := by
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card ι)).mpr
  calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => hf i)
    _ = _ := by simp; ring

theorem complex_finite_average_sub [Nonempty ι] (f : ι → ℂ) (c : ℂ) :
    (∑ i, f i)/(Fintype.card ι:ℂ)-c = (∑ i, (f i-c))/(Fintype.card ι:ℂ) := by
  have hN : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  <;> ring

theorem normalizedVertexBlock_norm_le_of_entries [Nonempty ι]
    (G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) {B : ℝ} (hB : 0 ≤ B) (hG : ∀ p q, ‖G p q‖ ≤ B) :
    ‖normalizedVertexBlock G‖ ≤ 2*B := by
  apply finTwoMatrix_norm_le_of_entries _ hB
  intro a b
  exact complex_finite_average_norm_le _ hB (fun i => hG _ _)

theorem normalizedVertexBlock_sub_norm_le [Nonempty ι]
    (G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ i, ‖vertexBlock G i i-M‖ ≤ B) :
    ‖normalizedVertexBlock G-M‖ ≤ 2*B := by
  apply finTwoMatrix_norm_le_of_entries _ hB
  intro a b
  change ‖((∑ i, G (vertexIndex i a) (vertexIndex i b))/(Fintype.card ι:ℂ))-M a b‖ ≤ B
  rw [complex_finite_average_sub]
  apply complex_finite_average_norm_le _ hB
  intro i
  exact (matrix_entry_norm_le_operator (vertexBlock G i i-M) a b).trans (hG i)

def normalizedMeanReciprocalBlock (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z ξ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  normalizedVertexBlock (meanReciprocalResolvent P D S z ξ)

theorem normalizedMeanReciprocalBlock_norm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (hn : 0 < n) (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ‖normalizedMeanReciprocalBlock P D S z ξ‖ ≤ 2/ξ.im := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hh := normalizedVertexBlock_norm_le_of_entries
    (meanReciprocalResolvent P D S z ξ) (show 0 ≤ 1/ξ.im by positivity)
    (meanReciprocalResolvent_entry_norm_le P D S z hξ)
  exact hh.trans_eq (by ring)

theorem normalizedMeanReciprocalBlock_differentiableAt (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    DifferentiableAt ℂ (normalizedMeanReciprocalBlock P D S z) ξ := by
  have hh := normalizedVertexBlockLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt ξ
    (meanReciprocalResolvent_hasDerivAt P D S z hξ)
  exact hh.differentiableAt

theorem normalizedMeanReciprocalBlock_lipschitz (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (hn : 0 < n) (S : Profile (Fin n)) (z : ℂ) {ξ ζ : ℂ} (hξ : 0 < ξ.im) (hζ : 0 < ζ.im) :
    ‖normalizedMeanReciprocalBlock P D S z ξ-normalizedMeanReciprocalBlock P D S z ζ‖ ≤
      2*‖ξ-ζ‖/(ξ.im*ζ.im) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm : ‖meanReciprocalResolvent P D S z ξ-meanReciprocalResolvent P D S z ζ‖ ≤
      ‖ξ-ζ‖/(ξ.im*ζ.im) :=
    expectedHermitianResolvent_lipschitz_bound _ _ (continuous_reciprocalHermitization P D S z)
      (fun w => hermitization_isHermitian _) hξ hζ
  have he : normalizedMeanReciprocalBlock P D S z ξ-normalizedMeanReciprocalBlock P D S z ζ =
      normalizedVertexBlock (meanReciprocalResolvent P D S z ξ-meanReciprocalResolvent P D S z ζ) :=
    (normalizedVertexBlockLinear.map_sub _ _).symm
  rw [he]
  have hh := normalizedVertexBlock_norm_le_of_entries _
    (show 0 ≤ ‖ξ-ζ‖/(ξ.im*ζ.im) by positivity) (fun p q =>
      (matrix_entry_norm_le_operator _ p q).trans hm)
  exact hh.trans_eq (by ring)

theorem normalizedMeanReciprocalBlock_large_height_bound (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {η : ℝ} (hη : 4 < η) :
    ‖normalizedMeanReciprocalBlock P D S z ((η:ℂ)*Complex.I)-
      dysonReferenceBlock (ellipticDysonV P.rho z η) (ellipticDysonB P.rho z η)‖ ≤
      2*((2/η)*(2*reciprocalDysonError P D CP CD M ε ((η:ℂ)*Complex.I))/(1-2*(2/η)^2)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hη0 : 0 < η := by linarith
  have hξ : 0 < (((η:ℂ)*Complex.I).im) := by simpa using! hη0
  have hden : 0 < 1-2*(2/η)^2 := sub_pos.mpr (large_height_contraction_factor hη)
  have hδ := reciprocalDysonError_nonneg P D CP CD hM hε hξ
  apply normalizedVertexBlock_sub_norm_le _ _ (by positivity)
  intro i
  exact reciprocal_vertexBlock_large_height_bound P D hτ hP hD hLP hLD S hS hε hb z hM hu hv hη i

theorem normalizedMeanReciprocalBlock_large_height_tendsto (P : PairLaw) (D : DiagonalLaw)
    (hτ : P.tau=(P.rho:ℂ))
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    (S : ProfileSequence) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂P.law, ‖P.U x‖ ≤ M) (hv : ∀ᵐ x ∂P.law, ‖P.V x‖ ≤ M)
    {η : ℝ} (hη : 4 < η) :
    Tendsto (fun n => normalizedMeanReciprocalBlock P D (S.S n) z ((η:ℂ)*Complex.I)) atTop
      (nhds (dysonReferenceBlock (ellipticDysonV P.rho z η) (ellipticDysonB P.rho z η))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => normalizedMeanReciprocalBlock_large_height_bound P D hτ hP hD hLP hLD
      (Nat.succ_pos n) (S.S n) (S.stochastic n) (S.epsilon_nonneg n) (S.entry_le n) z hM hu hv hη)
  have hh := ((((reciprocalDysonError_tendsto_zero P D CP CD M ((η:ℂ)*Complex.I) S.vanishing).const_mul 2).const_mul
    (2/η)).div_const (1-2*(2/η)^2)).const_mul 2
  simpa using! hh

end EllipticLaw
