module

public import EllipticLaw.Appendix.ExpectedHermitianResolvent
public import EllipticLaw.Appendix.HermitizedResolventRows
public import EllipticLaw.Appendix.MatrixFrobeniusMoment

/-! # Actual expected reciprocal resolvents and their finite row equations -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def reciprocalResolvent (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z ξ : ℂ) (w : SampleSpace P D n) :=
  hermitianResolvent (hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) ξ

def meanReciprocalResolvent (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z ξ : ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  ∫ w, reciprocalResolvent P D S z ξ w ∂sampleMeasure P D n

theorem continuous_reciprocalHermitization (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) :
    Continuous (fun w => hermitization (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w)) :=
  hermitizationLinear.toContinuousLinearMap.continuous.comp
    (continuous_const.sub (reciprocalMatrix_continuous P D S))

theorem reciprocalResolvent_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    Integrable (reciprocalResolvent P D S z ξ) (sampleMeasure P D n) :=
  integrable_hermitianResolvent _ _ (continuous_reciprocalHermitization P D S z)
    (fun w => hermitization_isHermitian _) hξ

theorem meanReciprocalResolvent_apply (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    meanReciprocalResolvent P D S z ξ p q =
      ∫ w, reciprocalResolvent P D S z ξ w p q ∂sampleMeasure P D n :=
  ((matrixEntryCLM p q).integral_comp_comm (reciprocalResolvent_integrable P D S z hξ)).symm

theorem reciprocalResolvent_entry_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    Integrable (fun w => reciprocalResolvent P D S z ξ w p q) (sampleMeasure P D n) :=
  (matrixEntryCLM p q).integrable_comp (reciprocalResolvent_integrable P D S z hξ)

theorem reciprocalResolvent_entry_norm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (w : SampleSpace P D n) (p q : Fin n ⊕ Fin n) :
    ‖reciprocalResolvent P D S z ξ w p q‖ ≤ 1/ξ.im :=
  hermitianResolvent_entry_bound _ (hermitization_isHermitian _) hξ p q

theorem meanReciprocalResolvent_entry_norm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (p q : Fin n ⊕ Fin n) :
    ‖meanReciprocalResolvent P D S z ξ p q‖ ≤ 1/ξ.im :=
  expectedHermitianResolvent_entry_norm_le _ _ (fun w => hermitization_isHermitian _) hξ p q

theorem meanReciprocalResolvent_hasDerivAt (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    HasDerivAt (meanReciprocalResolvent P D S z)
      (∫ w, reciprocalResolvent P D S z ξ w^2 ∂sampleMeasure P D n) ξ :=
  hasDerivAt_expectedHermitianResolvent _ _ (continuous_reciprocalHermitization P D S z)
    (fun w => hermitization_isHermitian _) hξ

theorem reciprocalResolvent_entry_kernel_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (p q a b : Fin n ⊕ Fin n) (c : ℂ) :
    Integrable (fun w => reciprocalResolvent P D S z ξ w p q*c*
      reciprocalResolvent P D S z ξ w a b) (sampleMeasure P D n) :=
  ((reciprocalResolvent_entry_integrable P D S z hξ p q).mul_const c).mul_bdd
    (reciprocalResolvent_entry_integrable P D S z hξ a b).aestronglyMeasurable
    (ae_of_all _ (fun w => reciprocalResolvent_entry_norm_le P D S z hξ w a b))

theorem reciprocalMatrix_entry_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (i j : Fin n) :
    Integrable (fun w => reciprocalMatrix P D S w i j) (sampleMeasure P D n) := by
  have hm : AEStronglyMeasurable (fun w => reciprocalMatrix P D S w i j) (sampleMeasure P D n) :=
    ((matrixEntryCLM i j).continuous.comp (reciprocalMatrix_continuous P D S)).aestronglyMeasurable
  have hp := (memLp_two_iff_integrable_sq_norm hm).mpr
    (reciprocalMatrix_entry_second_moment P D S hS i j).1
  exact hp.integrable (by norm_num)

theorem reciprocalMatrix_resolvent_product_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (p q : Fin n ⊕ Fin n) :
    Integrable (fun w => (-reciprocalMatrix P D S w i j)*reciprocalResolvent P D S z ξ w p q)
      (sampleMeasure P D n) :=
  (reciprocalMatrix_entry_integrable P D S hS i j).neg.mul_bdd
    (reciprocalResolvent_entry_integrable P D S z hξ p q).aestronglyMeasurable
    (ae_of_all _ (fun w => reciprocalResolvent_entry_norm_le P D S z hξ w p q))

theorem meanReciprocalResolvent_upper_row (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i : Fin n) (q : Fin n ⊕ Fin n) :
    z*meanReciprocalResolvent P D S z ξ (Sum.inr i) q-
      ξ*meanReciprocalResolvent P D S z ξ (Sum.inl i) q+
      (∑ j, ∫ w, (-reciprocalMatrix P D S w i j)*reciprocalResolvent P D S z ξ w (Sum.inr j) q
        ∂sampleMeasure P D n) = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inl i) q := by
  have h1 := (reciprocalResolvent_entry_integrable P D S z hξ (Sum.inr i) q).const_mul z
  have h2 := (reciprocalResolvent_entry_integrable P D S z hξ (Sum.inl i) q).const_mul ξ
  have h3 := integrable_finsetSum Finset.univ (fun j _ =>
    reciprocalMatrix_resolvent_product_integrable P D S hS z hξ i j (Sum.inr j) q)
  have he := integral_congr_ae (ae_of_all (sampleMeasure P D n) (fun w =>
    shifted_hermitization_resolvent_upper_row (reciprocalMatrix P D S w) z hξ.ne' i q))
  change (∫ w, z*reciprocalResolvent P D S z ξ w (Sum.inr i) q-
    ξ*reciprocalResolvent P D S z ξ w (Sum.inl i) q+
    (∑ j, (-reciprocalMatrix P D S w i j)*reciprocalResolvent P D S z ξ w (Sum.inr j) q)
      ∂sampleMeasure P D n) = ∫ _ : SampleSpace P D n,
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inl i) q ∂sampleMeasure P D n at he
  have hadd := integral_add (h1.sub h2) h3
  dsimp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => reciprocalMatrix_resolvent_product_integrable P D S hS z hξ i j (Sum.inr j) q),
    integral_const,probReal_univ,one_smul] at he
  simpa only [meanReciprocalResolvent_apply P D S z hξ,reciprocalResolvent] using! he

theorem reciprocalMatrix_conj_resolvent_product_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (p q : Fin n ⊕ Fin n) :
    Integrable (fun w => (-conj (reciprocalMatrix P D S w i j))*reciprocalResolvent P D S z ξ w p q)
      (sampleMeasure P D n) :=
  (Complex.conjCLE.toContinuousLinearMap.integrable_comp
    (reciprocalMatrix_entry_integrable P D S hS i j)).neg.mul_bdd
    (reciprocalResolvent_entry_integrable P D S z hξ p q).aestronglyMeasurable
    (ae_of_all _ (fun w => reciprocalResolvent_entry_norm_le P D S z hξ w p q))

theorem meanReciprocalResolvent_lower_row (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i : Fin n) (q : Fin n ⊕ Fin n) :
    (conj z)*meanReciprocalResolvent P D S z ξ (Sum.inl i) q-
      ξ*meanReciprocalResolvent P D S z ξ (Sum.inr i) q+
      (∑ j, ∫ w, (-conj (reciprocalMatrix P D S w j i))*reciprocalResolvent P D S z ξ w (Sum.inl j) q
        ∂sampleMeasure P D n) = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inr i) q := by
  have h1 := (reciprocalResolvent_entry_integrable P D S z hξ (Sum.inl i) q).const_mul (conj z)
  have h2 := (reciprocalResolvent_entry_integrable P D S z hξ (Sum.inr i) q).const_mul ξ
  have h3 := integrable_finsetSum Finset.univ (fun j _ =>
    reciprocalMatrix_conj_resolvent_product_integrable P D S hS z hξ j i (Sum.inl j) q)
  have he := integral_congr_ae (ae_of_all (sampleMeasure P D n) (fun w =>
    shifted_hermitization_resolvent_lower_row (reciprocalMatrix P D S w) z hξ.ne' i q))
  change (∫ w, (conj z)*reciprocalResolvent P D S z ξ w (Sum.inl i) q-
    ξ*reciprocalResolvent P D S z ξ w (Sum.inr i) q+
    (∑ j, (-conj (reciprocalMatrix P D S w j i))*reciprocalResolvent P D S z ξ w (Sum.inl j) q)
      ∂sampleMeasure P D n) = ∫ _ : SampleSpace P D n,
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (Sum.inr i) q ∂sampleMeasure P D n at he
  have hadd := integral_add (h1.sub h2) h3
  dsimp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => reciprocalMatrix_conj_resolvent_product_integrable P D S hS z hξ j i (Sum.inl j) q),
    integral_const,probReal_univ,one_smul] at he
  simpa only [meanReciprocalResolvent_apply P D S z hξ,reciprocalResolvent] using! he

end EllipticLaw
