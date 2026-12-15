module

public import EllipticLaw.Appendix.ReciprocalResolventMean

/-! # The diagonal-label contribution vanishes with the maximum profile entry -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem reciprocalMatrix_entry_meanNorm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (i j : Fin n) :
    (∫ w, ‖reciprocalMatrix P D S w i j‖ ∂sampleMeasure P D n) ≤ Real.sqrt (S i j) := by
  have hi := (reciprocalMatrix_entry_integrable P D S hS i j).norm
  have hs := reciprocalMatrix_entry_second_moment P D S hS i j
  have hh := integral_sq_le_integral_square hi hs.1
  rw [hs.2] at hh
  exact (Real.le_sqrt (integral_nonneg (fun w => norm_nonneg _)) (hS i j)).mpr hh

theorem reciprocalMatrix_resolvent_meanProduct_norm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (p q : Fin n ⊕ Fin n) :
    ‖∫ w, (-reciprocalMatrix P D S w i j)*reciprocalResolvent P D S z ξ w p q
      ∂sampleMeasure P D n‖ ≤ Real.sqrt (S i j)/ξ.im := by
  have hi := (reciprocalMatrix_entry_integrable P D S hS i j).norm.div_const ξ.im
  have hh : ‖∫ w, (-reciprocalMatrix P D S w i j)*reciprocalResolvent P D S z ξ w p q
      ∂sampleMeasure P D n‖ ≤ ∫ w, ‖reciprocalMatrix P D S w i j‖/ξ.im ∂sampleMeasure P D n := by
    apply norm_integral_le_of_norm_le hi
    apply ae_of_all
    intro w
    rw [norm_mul,norm_neg]
    exact (mul_le_mul_of_nonneg_left (reciprocalResolvent_entry_norm_le P D S z hξ w p q)
      (norm_nonneg _)).trans_eq (by ring)
  rw [integral_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right (reciprocalMatrix_entry_meanNorm_le P D S hS i j) hξ.le)

theorem reciprocalMatrix_conj_resolvent_meanProduct_norm_le (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im)
    (i j : Fin n) (p q : Fin n ⊕ Fin n) :
    ‖∫ w, (-conj (reciprocalMatrix P D S w i j))*reciprocalResolvent P D S z ξ w p q
      ∂sampleMeasure P D n‖ ≤ Real.sqrt (S i j)/ξ.im := by
  have hi := (reciprocalMatrix_entry_integrable P D S hS i j).norm.div_const ξ.im
  have hh : ‖∫ w, (-conj (reciprocalMatrix P D S w i j))*reciprocalResolvent P D S z ξ w p q
      ∂sampleMeasure P D n‖ ≤ ∫ w, ‖reciprocalMatrix P D S w i j‖/ξ.im ∂sampleMeasure P D n := by
    apply norm_integral_le_of_norm_le hi
    apply ae_of_all
    intro w
    rw [norm_mul,norm_neg,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (reciprocalResolvent_entry_norm_le P D S z hξ w p q)
      (norm_nonneg _)).trans_eq (by ring)
  rw [integral_div] at hh
  exact hh.trans (div_le_div_of_nonneg_right (reciprocalMatrix_entry_meanNorm_le P D S hS i j) hξ.le)

end EllipticLaw
