module

public import EllipticLaw.Appendix.DeterminantBlockFeatures

/-! # Appendix A.4: global logarithmic integrability of the actual determinant -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem determinant_log_integrability_of_witness (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (ω₀ : SampleSpace P D n) (hne : characteristicDeterminant (reciprocalMatrix P D S ω₀) z ≠ 0) :
    (∀ᵐ ω ∂sampleMeasure P D n, characteristicDeterminant (reciprocalMatrix P D S ω) z ≠ 0) ∧
      Integrable (fun ω => Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖)
        (sampleMeasure P D n) := by
  let φ := matrixBlockAffineFeature P D (n := n)
  let a : Equiv.Perm (Fin n) → (b : MatrixBlockIndex n) → matrixBlockAffineIndex P D b → ℂ :=
    fun σ b => Classical.choose (matrixBlockFactor_exists_affine_coefficients P D S z σ b)
  let c : Equiv.Perm (Fin n) → ℂ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let F := finiteBlockPolynomial φ Finset.univ c a
  let e := matrixBlockSampleEquiv P D n
  have hrep (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
      F x = characteristicDeterminant (reciprocalMatrix P D S (e x)) z := by
    rw [determinant_eq_matrixBlock_sum P D S hsym]
    unfold F finiteBlockPolynomial
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    exact (Classical.choose_spec (matrixBlockFactor_exists_affine_coefficients P D S z σ b) (x b)).symm
  have hm : Measurable F := finiteBlockPolynomial_measurable φ
    (fun b k => (matrixPolynomialBlockSystem P D b).measurable k) Finset.univ c a
  have hω : F (e.symm ω₀) ≠ 0 := by
    rw [hrep, e.apply_symm_apply]
    exact hne
  have hpoly := finiteBlockPolynomial_log_integrable (matrixBlockMeasure P D n) φ
    (matrixPolynomialBlockSystem P D) Finset.univ c a (e.symm ω₀) hω
  have he := matrixBlockSampleEquiv_measurePreserving P D n
  have heval (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
      characteristicDeterminant (reciprocalMatrix P D S (matrixBlockSampleEquiv P D n x)) z =
        finiteBlockPolynomial φ Finset.univ c a x := (hrep x).symm
  have hfun : (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z) = F ∘ e.symm := by
    funext ω
    simp only [Function.comp_def, hrep, e.apply_symm_apply]
  have hdetm : Measurable (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z) := by
    rw [hfun]
    exact hm.comp e.symm.measurable
  constructor
  · have hset : MeasurableSet {ω | characteristicDeterminant (reciprocalMatrix P D S ω) z ≠ 0} :=
      (measurableSet_eq_fun hdetm measurable_const).compl
    rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable hset]
    simpa only [heval] using! hpoly.1
  · apply (he.integrable_comp hdetm.norm.log.aestronglyMeasurable).mp
    simpa only [Function.comp_def, heval] using! hpoly.2

theorem determinant_log_integrability_of_nonzero (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (hne : (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z) ≠ 0) :
    (∀ᵐ ω ∂sampleMeasure P D n, characteristicDeterminant (reciprocalMatrix P D S ω) z ≠ 0) ∧
      Integrable (fun ω => Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖)
        (sampleMeasure P D n) := by
  obtain ⟨ω, hω⟩ : ∃ ω, characteristicDeterminant (reciprocalMatrix P D S ω) z ≠ 0 := by
    by_contra! hh
    apply hne
    funext ω
    exact hh ω
  exact determinant_log_integrability_of_witness P D S hsym z ω hω

theorem determinant_log_integrability_off_zero (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) {z : ℂ} (hz : z ≠ 0) :
    (∀ᵐ ω ∂sampleMeasure P D n, characteristicDeterminant (reciprocalMatrix P D S ω) z ≠ 0) ∧
      Integrable (fun ω => Real.log ‖characteristicDeterminant (reciprocalMatrix P D S ω) z‖)
        (sampleMeasure P D n) :=
  determinant_log_integrability_of_witness P D S hsym z 0 (determinant_zero_noise_ne_zero P D S hz)

end EllipticLaw
