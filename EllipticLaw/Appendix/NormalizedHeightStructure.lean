module

public import EllipticLaw.Appendix.NormalizedResolventBlock
public import EllipticLaw.Appendix.ExpectedRegularizedHeight

/-! # Exact positive-height structure of the averaged expected resolvent -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix Filter Set
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem normalizedMeanReciprocalBlock_apply_integral (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (a b : Fin 2) :
    normalizedMeanReciprocalBlock P D S z ξ a b =
      ∫ w, normalizedVertexBlock (reciprocalResolvent P D S z ξ w) a b ∂sampleMeasure P D n := by
  let L : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    normalizedVertexBlockLinear.toContinuousLinearMap
  have hR := reciprocalResolvent_integrable P D S z hξ
  have h1 := L.integral_comp_comm hR
  have h2 := (matrixEntryCLM a b).integral_comp_comm (L.integrable_comp hR)
  have hh := (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A a b) h1).symm.trans h2.symm
  exact hh

theorem normalizedVertexBlock_height_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (a : Fin 2) :
    normalizedVertexBlock (hermitianResolvent (hermitization A) ((η:ℂ)*Complex.I)) a a =
      (regularizedHeightTrace A η:ℂ)*Complex.I := by
  fin_cases a
  · simpa [normalizedVertexBlock,vertexIndex,hermitizedDiagonalMean] using!
      hermitizedDiagonalMean_height A hη true
  · simpa [normalizedVertexBlock,vertexIndex,hermitizedDiagonalMean] using!
      hermitizedDiagonalMean_height A hη false

theorem normalizedVertexBlock_height_off_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    normalizedVertexBlock (hermitianResolvent (hermitization A) ((η:ℂ)*Complex.I)) 1 0 =
      conj (normalizedVertexBlock (hermitianResolvent (hermitization A) ((η:ℂ)*Complex.I)) 0 1) := by
  simpa [normalizedVertexBlock,vertexIndex,hermitizedOffDiagonalMean] using!
    hermitized_lowerOffDiagonalMean_height A hη

theorem normalizedMeanReciprocalBlock_height_diagonal (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (hn : 0 < n) (S : Profile (Fin n)) (z : ℂ) {η : ℝ} (hη : 0 < η) (a : Fin 2) :
    normalizedMeanReciprocalBlock P D S z ((η:ℂ)*Complex.I) a a =
      (expectedRegularizedHeightTrace (sampleMeasure P D n)
        (fun w => Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η:ℂ)*Complex.I := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hξ : 0 < (((η:ℂ)*Complex.I).im) := by simpa using! hη
  rw [normalizedMeanReciprocalBlock_apply_integral P D S z hξ]
  simp_rw [reciprocalResolvent,normalizedVertexBlock_height_diagonal _ hη a]
  rw [integral_mul_const,integral_complex_ofReal]
  rfl

theorem normalizedMeanReciprocalBlock_height_off_conj (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    normalizedMeanReciprocalBlock P D S z ((η:ℂ)*Complex.I) 1 0 =
      conj (normalizedMeanReciprocalBlock P D S z ((η:ℂ)*Complex.I) 0 1) := by
  have hξ : 0 < (((η:ℂ)*Complex.I).im) := by simpa using! hη
  rw [normalizedMeanReciprocalBlock_apply_integral P D S z hξ,
    normalizedMeanReciprocalBlock_apply_integral P D S z hξ,← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ (fun w => normalizedVertexBlock_height_off_conj _ hη)

def nonnegativeHeightBlockSet : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {A | (A 0 0).re=0 ∧ A 1 1=A 0 0 ∧ A 1 0=conj (A 0 1) ∧ 0 ≤ (A 0 0).im}

theorem nonnegativeHeightBlockSet_isClosed : IsClosed nonnegativeHeightBlockSet := by
  have h1 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | (A 0 0).re=0} :=
    isClosed_eq (Complex.continuous_re.comp (matrixEntryCLM 0 0).continuous) continuous_const
  have h2 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A 1 1=A 0 0} :=
    isClosed_eq (matrixEntryCLM 1 1).continuous (matrixEntryCLM 0 0).continuous
  have h3 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A 1 0=conj (A 0 1)} :=
    isClosed_eq (matrixEntryCLM 1 0).continuous (Complex.continuous_conj.comp (matrixEntryCLM 0 1).continuous)
  have h4 : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | 0 ≤ (A 0 0).im} :=
    isClosed_le continuous_const (Complex.continuous_im.comp (matrixEntryCLM 0 0).continuous)
  exact h1.inter (h2.inter (h3.inter h4))

theorem normalizedMeanReciprocalBlock_mem_heightSet (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (hn : 0 < n) (S : Profile (Fin n)) (z : ℂ) {η : ℝ} (hη : 0 < η) :
    normalizedMeanReciprocalBlock P D S z ((η:ℂ)*Complex.I) ∈ nonnegativeHeightBlockSet := by
  have h0 := normalizedMeanReciprocalBlock_height_diagonal P D hn S z hη 0
  have h1 := normalizedMeanReciprocalBlock_height_diagonal P D hn S z hη 1
  have hnonneg : 0 ≤ expectedRegularizedHeightTrace (sampleMeasure P D n)
      (fun w => Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η :=
    integral_nonneg (fun w => regularizedHeightTrace_nonneg _ hη)
  refine ⟨?_,h1.trans h0.symm,normalizedMeanReciprocalBlock_height_off_conj P D S z hη,?_⟩
  · rw [h0]
    simp
  · rw [h0]
    simpa using! hnonneg

theorem matrix_eq_referenceBlock_of_heightSet (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A ∈ nonnegativeHeightBlockSet) :
    A=dysonReferenceBlock (A 0 0).im (-A 0 1) := by
  have hdiag : A 0 0=(((A 0 0).im:ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · simpa using hA.1
    · simp
  ext a b
  fin_cases a <;> fin_cases b
  · simpa [dysonReferenceBlock] using! hdiag
  · simp [dysonReferenceBlock]
  · simpa [dysonReferenceBlock] using! hA.2.2.1
  · simpa [dysonReferenceBlock] using! hA.2.1.trans hdiag

end EllipticLaw
