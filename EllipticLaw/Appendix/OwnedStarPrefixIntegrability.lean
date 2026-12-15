module

public import EllipticLaw.Appendix.OwnedStarSampling
public import EllipticLaw.Appendix.FrozenBlockPolynomials
public import EllipticLaw.Appendix.DeterminantBlockFeatures
public import EllipticLaw.Appendix.FutureAveragingGeometry

/-! # Every frozen-prefix determinant logarithm is integrable

Even an identically zero frozen slice is covered, using Lean's total logarithm.
Nonzero slices use the proved independent polynomial-block induction.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem determinant_finiteBlockPolynomial_representation (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    ∃ (c : Equiv.Perm (Fin n) → ℂ)
      (a : Equiv.Perm (Fin n) → (b : MatrixBlockIndex n) → matrixBlockAffineIndex P D b → ℂ),
      ∀ x, characteristicDeterminant
        (reciprocalMatrix P D S (matrixBlockSampleEquiv P D n x)) z =
          finiteBlockPolynomial (matrixBlockAffineFeature P D) Finset.univ c a x := by
  let a : Equiv.Perm (Fin n) → (b : MatrixBlockIndex n) → matrixBlockAffineIndex P D b → ℂ :=
    fun σ b => Classical.choose (matrixBlockFactor_exists_affine_coefficients P D S z σ b)
  refine ⟨fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ), a, ?_⟩
  intro x
  rw [determinant_eq_matrixBlock_sum P D S hsym]
  unfold finiteBlockPolynomial
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  exact Classical.choose_spec (matrixBlockFactor_exists_affine_coefficients P D S z σ b) (x b)

theorem determinant_frozen_block_log_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (T : Finset (MatrixBlockIndex n))
    (x : (b : MatrixBlockIndex n) → matrixBlockCoordinates P D n b) :
    Integrable (fun y => Real.log ‖characteristicDeterminant
      (reciprocalMatrix P D S (matrixBlockSampleEquiv P D n (freezeCoordinates T x y))) z‖)
        (Measure.pi (matrixBlockMeasure P D n)) := by
  obtain ⟨c, a, hrep⟩ := determinant_finiteBlockPolynomial_representation P D S hsym z
  simp_rw [hrep]
  exact finiteBlockPolynomial_frozen_log_integrable (matrixBlockMeasure P D n)
    (matrixBlockAffineFeature P D) (matrixPolynomialBlockSystem P D) Finset.univ T c a x

def matrixBlockOwner {n : ℕ} : MatrixBlockIndex n → Fin n
  | .inl i => i
  | .inr e => e.1.1

theorem matrixBlockSampleEquiv_symm_diagonal (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (x : SampleSpace P D n) (i : Fin n) :
    (matrixBlockSampleEquiv P D n).symm x (.inl i) = x.1 i := rfl

theorem matrixBlockSampleEquiv_symm_pair (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (x : SampleSpace P D n) (e : UpperEdge n) :
    (matrixBlockSampleEquiv P D n).symm x (.inr e) = x.2 e := rfl

theorem assembleOwnedStars_fixedPrefix_blocks (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (k : ℕ) (x y : IndependentStars P D n) :
    (matrixBlockSampleEquiv P D n).symm (assembleOwnedStars P D (fixedPrefix k x y)) =
      freezeCoordinates (Finset.univ.filter (fun b : MatrixBlockIndex n => (matrixBlockOwner b).val < k))
        ((matrixBlockSampleEquiv P D n).symm (assembleOwnedStars P D x))
        ((matrixBlockSampleEquiv P D n).symm (assembleOwnedStars P D y)) := by
  funext b
  cases b with
  | inl i =>
    by_cases hi : i.val < k <;>
      simp [matrixBlockSampleEquiv_symm_diagonal, freezeCoordinates, assembleOwnedStars, fixedPrefix,
        matrixBlockOwner, hi]
  | inr e =>
    by_cases he : e.1.1.val < k <;>
      simp [matrixBlockSampleEquiv_symm_pair, freezeCoordinates, assembleOwnedStars, fixedPrefix,
        matrixBlockOwner, he]

theorem ownedStar_prefix_log_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ)
    (k : ℕ) (x : IndependentStars P D n) :
    Integrable (fun y => Real.log ‖characteristicDeterminant
      (reciprocalMatrix P D S (assembleOwnedStars P D (fixedPrefix k x y))) z‖)
        (independentStarMeasure P D n) := by
  let e := matrixBlockSampleEquiv P D n
  have hMP := ((matrixBlockSampleEquiv_measurePreserving P D n).symm e).comp
    (assembleOwnedStars_measurePreserving P D n)
  have hh := hMP.integrable_comp_of_integrable
    (determinant_frozen_block_log_integrable P D S hsym z
      (Finset.univ.filter (fun b : MatrixBlockIndex n => (matrixBlockOwner b).val < k))
      (e.symm (assembleOwnedStars P D x)))
  have heq (y : IndependentStars P D n) :
      e (freezeCoordinates (Finset.univ.filter (fun b : MatrixBlockIndex n => (matrixBlockOwner b).val < k))
        (e.symm (assembleOwnedStars P D x)) (e.symm (assembleOwnedStars P D y))) =
          assembleOwnedStars P D (fixedPrefix k x y) := by
    rw [← assembleOwnedStars_fixedPrefix_blocks P D k x y, e.apply_symm_apply]
  apply hh.congr
  filter_upwards [] with y
  change Real.log ‖characteristicDeterminant (reciprocalMatrix P D S
    (e (freezeCoordinates _ (e.symm (assembleOwnedStars P D x))
      (e.symm (assembleOwnedStars P D y))))) z‖ = _
  rw [heq]

end EllipticLaw
