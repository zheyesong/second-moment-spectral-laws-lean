module

public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # The exact expected squared Frobenius norm of the actual matrix

This verifies the identity N^{-1} E ||X_N||_F^2 = 1 used at the end of
Section 3. No fourth moments and no independence between dimensions enter.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def matrixFrobeniusSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem matrixFrobeniusSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : 0 ≤ matrixFrobeniusSq A := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem norm_sqrt_scaled_sq (s : ℝ) (hs : 0 ≤ s) (w : ℂ) :
    ‖(Real.sqrt s : ℂ) * w‖ ^ 2 = s * ‖w‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hs]

theorem scaled_label_second_moment {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} {T : Ω → E} (hT : MeasurePreserving T μ ν)
    (L : E → ℂ) (hi : Integrable (fun x => ‖L x‖ ^ 2) ν)
    (hv : (∫ x, ‖L x‖ ^ 2 ∂ν) = 1) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x => ‖(Real.sqrt s : ℂ) * L (T x)‖ ^ 2) μ ∧
      (∫ x, ‖(Real.sqrt s : ℂ) * L (T x)‖ ^ 2 ∂μ) = s := by
  have hcomp : Integrable (fun x => ‖L (T x)‖ ^ 2) μ :=
    hT.integrable_comp_of_integrable hi
  simp_rw [norm_sqrt_scaled_sq s hs]
  refine ⟨hcomp.const_mul s, ?_⟩
  rw [integral_const_mul, integral_comp_measurePreserving hT hi.aestronglyMeasurable, hv,
    mul_one]

theorem sampleMeasure_diagonal_map (P : PairLaw) (D : DiagonalLaw) (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun x : SampleSpace P D n => x.1 i) (sampleMeasure P D n) D.law :=
  (measurePreserving_eval (fun _ : Fin n => D.law) i).comp measurePreserving_fst

theorem sampleMeasure_pair_map (P : PairLaw) (D : DiagonalLaw) (n : ℕ) (e : UpperEdge n) :
    MeasurePreserving (fun x : SampleSpace P D n => x.2 e) (sampleMeasure P D n) P.law :=
  (measurePreserving_eval (fun _ : UpperEdge n => P.law) e).comp measurePreserving_snd

theorem reciprocalMatrix_entry_second_moment (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (i j : Fin n) :
    Integrable (fun x => ‖reciprocalMatrix P D S x i j‖ ^ 2) (sampleMeasure P D n) ∧
      (∫ x, ‖reciprocalMatrix P D S x i j‖ ^ 2 ∂sampleMeasure P D n) = S i j := by
  by_cases hij : i < j
  · simpa only [reciprocalMatrix, dite_eq_left hij] using!
      scaled_label_second_moment (sampleMeasure_pair_map P D n ⟨(i, j), hij⟩)
        P.U P.square_integrable_U P.variance_U (S i j) (hS i j)
  · by_cases hji : j < i
    · simpa only [reciprocalMatrix, dite_eq_right hij, dite_eq_left hji] using!
        scaled_label_second_moment (sampleMeasure_pair_map P D n ⟨(j, i), hji⟩)
          P.V P.square_integrable_V P.variance_V (S i j) (hS i j)
    · simpa only [reciprocalMatrix, dite_eq_right hij, dite_eq_right hji] using!
        scaled_label_second_moment (sampleMeasure_diagonal_map P D n i)
          D.label D.square_integrable D.variance (S i j) (hS i j)

theorem reciprocalMatrix_frobeniusSq_integrable (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) :
    Integrable (fun x => matrixFrobeniusSq (reciprocalMatrix P D S x))
      (sampleMeasure P D n) := by
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (reciprocalMatrix_entry_second_moment P D S hS i j).1))

theorem reciprocalMatrix_expected_frobeniusSq (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : SymmetricStochastic S) :
    (∫ x, matrixFrobeniusSq (reciprocalMatrix P D S x) ∂sampleMeasure P D n) = n := by
  unfold matrixFrobeniusSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (reciprocalMatrix_entry_second_moment P D S hS.nonneg i j).1))]
  simp_rw [integral_finsetSum _ (fun j _ =>
    (reciprocalMatrix_entry_second_moment P D S hS.nonneg _ j).1)]
  simp_rw [(reciprocalMatrix_entry_second_moment P D S hS.nonneg _ _).2, hS.row_sum]
  simp

theorem reciprocalMatrix_normalized_expected_frobeniusSq (P : PairLaw) (D : DiagonalLaw)
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : SymmetricStochastic S) :
    (∫ x, matrixFrobeniusSq (reciprocalMatrix P D S x) ∂sampleMeasure P D n) / n = 1 := by
  rw [reciprocalMatrix_expected_frobeniusSq P D S hS]
  exact div_self (by exact_mod_cast hn.ne')

end EllipticLaw
