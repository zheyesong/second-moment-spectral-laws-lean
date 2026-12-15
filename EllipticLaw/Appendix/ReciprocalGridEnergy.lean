module

public import EllipticLaw.Appendix.MatrixGradientComposition
public import EllipticLaw.Appendix.OwnedStarSampling

/-! # The profile-scaled energy bound for the actual reciprocal matrix input -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def supportForwardConstant (P : PairLaw) (D : DiagonalLaw) : ℝ :=
  1 + ‖P.U.toContinuousLinearMap‖ ^ 2 + ‖P.V.toContinuousLinearMap‖ ^ 2 +
    ‖D.label.toContinuousLinearMap‖ ^ 2

theorem supportForwardConstant_pos (P : PairLaw) (D : DiagonalLaw) : 0 < supportForwardConstant P D := by
  unfold supportForwardConstant
  positivity

theorem support_forward_square_bounds (P : PairLaw) (D : DiagonalLaw) :
    (∀ x, ‖P.U x‖ ^ 2 ≤ supportForwardConstant P D * ‖x‖ ^ 2) ∧
    (∀ x, ‖P.V x‖ ^ 2 ≤ supportForwardConstant P D * ‖x‖ ^ 2) ∧
    (∀ x, ‖D.label x‖ ^ 2 ≤ supportForwardConstant P D * ‖x‖ ^ 2) := by
  have hU (x : Coordinates P.dim) := pow_le_pow_left₀ (norm_nonneg _)
    (P.U.toContinuousLinearMap.le_opNorm x) 2
  have hV (x : Coordinates P.dim) := pow_le_pow_left₀ (norm_nonneg _)
    (P.V.toContinuousLinearMap.le_opNorm x) 2
  have hD (x : Coordinates D.dim) := pow_le_pow_left₀ (norm_nonneg _)
    (D.label.toContinuousLinearMap.le_opNorm x) 2
  simp only [mul_pow] at hU hV hD
  refine ⟨fun x => (hU x).trans ?_, fun x => (hV x).trans ?_, fun x => (hD x).trans ?_⟩ <;>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _) <;>
    unfold supportForwardConstant <;> nlinarith [sq_nonneg ‖P.U.toContinuousLinearMap‖,
      sq_nonneg ‖P.V.toContinuousLinearMap‖, sq_nonneg ‖D.label.toContinuousLinearMap‖]

def reciprocalGridMatrix (P : PairLaw) (D : DiagonalLaw) {n : ℕ} (S : Profile (Fin n))
    (u : Fin n → Coordinates D.dim) (v : Fin n → Fin n → Coordinates P.dim) :
    Matrix (Fin n) (Fin n) ℂ := reciprocalMatrix P D S (u, fun e => v e.1.1 e.1.2)

theorem reciprocalGridMatrix_entry_energy (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ i j, S i j ≤ ε)
    (u : Fin n → Coordinates D.dim) (v : Fin n → Fin n → Coordinates P.dim) (i j : Fin n) :
    ‖reciprocalGridMatrix P D S u v i j‖ ^ 2 ≤ ε * supportForwardConstant P D *
      ((if i = j then ‖u i‖ ^ 2 else 0) + ‖v i j‖ ^ 2 + ‖v j i‖ ^ 2) := by
  have hb := support_forward_square_bounds P D
  have hK := (supportForwardConstant_pos P D).le
  have hbase (s a b t : ℝ) (hs : 0 ≤ s) (hse : s ≤ ε) (ha : 0 ≤ a)
      (hab : a ≤ supportForwardConstant P D * b) (hbt : b ≤ t) :
      s * a ≤ ε * supportForwardConstant P D * t := by
    calc
      _ ≤ ε * a := mul_le_mul_of_nonneg_right hse ha
      _ ≤ ε * (supportForwardConstant P D * b) := mul_le_mul_of_nonneg_left hab hε
      _ ≤ ε * (supportForwardConstant P D * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbt hK) hε
      _ = _ := by ring
  by_cases hij : i < j
  · rw [reciprocalGridMatrix, reciprocalMatrix, dite_eq_left hij, norm_sqrt_scaled_sq _ (hS i j)]
    apply hbase _ _ _ _ (hS i j) (hbound i j) (sq_nonneg _) (hb.1 (v i j))
    have hd : 0 ≤ (if i = j then ‖u i‖ ^ 2 else 0) := by split_ifs <;> positivity
    nlinarith [sq_nonneg ‖v j i‖]
  · by_cases hji : j < i
    · rw [reciprocalGridMatrix, reciprocalMatrix, dite_eq_right hij, dite_eq_left hji,
        norm_sqrt_scaled_sq _ (hS i j)]
      apply hbase _ _ _ _ (hS i j) (hbound i j) (sq_nonneg _) (hb.2.1 (v j i))
      have hd : 0 ≤ (if i = j then ‖u i‖ ^ 2 else 0) := by split_ifs <;> positivity
      nlinarith [sq_nonneg ‖v i j‖]
    · have he : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      rw [reciprocalGridMatrix, reciprocalMatrix, dite_eq_right hij, dite_eq_right hji,
        norm_sqrt_scaled_sq _ (hS i j)]
      apply hbase _ _ _ _ (hS i j) (hbound i j) (sq_nonneg _) (hb.2.2 (u i))
      simp only [ite_eq_left he]
      nlinarith [sq_nonneg ‖v i j‖, sq_nonneg ‖v j i‖]

theorem reciprocalGridMatrix_frobenius_energy (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ i j, S i j ≤ ε)
    (u : Fin n → Coordinates D.dim) (v : Fin n → Fin n → Coordinates P.dim) :
    matrixFrobeniusSq (reciprocalGridMatrix P D S u v) ≤
      2 * supportForwardConstant P D * ε * ((∑ i, ‖u i‖ ^ 2) + ∑ i, ∑ j, ‖v i j‖ ^ 2) := by
  have ht : (∑ i, ∑ j, ‖v j i‖ ^ 2) = ∑ i, ∑ j, ‖v i j‖ ^ 2 := Finset.sum_comm
  have hd : (∑ i, ∑ j, if i = j then ‖u i‖ ^ 2 else 0) = ∑ i, ‖u i‖ ^ 2 := by simp
  calc
    _ ≤ ∑ i, ∑ j, ε * supportForwardConstant P D *
        ((if i = j then ‖u i‖ ^ 2 else 0) + ‖v i j‖ ^ 2 + ‖v j i‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        reciprocalGridMatrix_entry_energy P D S hS hε hbound u v i j))
    _ = ε * supportForwardConstant P D *
        ((∑ i, ‖u i‖ ^ 2) + 2 * ∑ i, ∑ j, ‖v i j‖ ^ 2) := by
      simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      rw [hd, ht]
      ring
    _ ≤ _ := by
      have hdiag : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hh := mul_le_mul_of_nonneg_left (show
        ((∑ i, ‖u i‖ ^ 2) + 2 * ∑ i, ∑ j, ‖v i j‖ ^ 2) ≤
        2 * ((∑ i, ‖u i‖ ^ 2) + ∑ i, ∑ j, ‖v i j‖ ^ 2) by linarith)
        (mul_nonneg hε (supportForwardConstant_pos P D).le)
      convert hh using 1
      ring

end EllipticLaw
