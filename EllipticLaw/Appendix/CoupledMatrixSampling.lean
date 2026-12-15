module

public import EllipticLaw.Appendix.SupportLawMatrixSampling
public import EllipticLaw.Appendix.CoupledStarMeanSquare
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # A direct independent-site coupling of the two reciprocal matrices -/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev CoupledMatrixSamples (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :=
  (Fin n → Coordinates D.dim × Coordinates D.dim) ×
    (UpperEdge n → Coordinates P.dim × Coordinates P.dim)

def coupledMatrixSampleMeasure {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) : Measure (CoupledMatrixSamples P D n) :=
  (Measure.pi (fun _ : Fin n => C.diagonalCoupling)).prod
    (Measure.pi (fun _ : UpperEdge n => C.pairCoupling))

instance coupledMatrixSampleMeasure_probability {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) : IsProbabilityMeasure (coupledMatrixSampleMeasure C n) := by
  unfold coupledMatrixSampleMeasure
  infer_instance

def coupledMatrixSampleLeft {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledMatrixSamples P D n) : SampleSpace P D n :=
  (fun i => (x.1 i).1,fun e => (x.2 e).1)

def coupledMatrixSampleRight {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledMatrixSamples P D n) : SampleSpace P D n :=
  (fun i => (x.1 i).2,fun e => (x.2 e).2)

theorem coupledMatrixSampleLeft_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving coupledMatrixSampleLeft (coupledMatrixSampleMeasure C n) (sampleMeasure P D n) :=
  (measurePreserving_pi _ _ (fun _ : Fin n => C.diagonal_fst_preserving)).prod
    (measurePreserving_pi _ _ (fun _ : UpperEdge n => C.pair_fst_preserving))

theorem coupledMatrixSampleRight_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving coupledMatrixSampleRight (coupledMatrixSampleMeasure C n) (C.target.sampleMeasure n) :=
  (measurePreserving_pi _ _ (fun _ : Fin n => C.diagonal_snd_preserving)).prod
    (measurePreserving_pi _ _ (fun _ : UpperEdge n => C.pair_snd_preserving))

theorem coupledMatrixSample_pair_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) {n : ℕ} (e : UpperEdge n) :
    MeasurePreserving (fun x : CoupledMatrixSamples P D n => x.2 e)
      (coupledMatrixSampleMeasure C n) C.pairCoupling :=
  (measurePreserving_eval (fun _ : UpperEdge n => C.pairCoupling) e).comp
    measurePreserving_snd

theorem coupledMatrixSample_diagonal_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun x : CoupledMatrixSamples P D n => x.1 i)
      (coupledMatrixSampleMeasure C n) C.diagonalCoupling :=
  (measurePreserving_eval (fun _ : Fin n => C.diagonalCoupling) i).comp
    measurePreserving_fst

theorem coupledReciprocal_entry_square_bound {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) {n : ℕ} (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    (i j : Fin n) :
    let f := fun x : CoupledMatrixSamples P D n =>
      ‖reciprocalMatrix P D S (coupledMatrixSampleLeft x) i j-
        reciprocalMatrix P D S (coupledMatrixSampleRight x) i j‖^2
    Integrable f (coupledMatrixSampleMeasure C n) ∧
      (∫ x, f x ∂coupledMatrixSampleMeasure C n) ≤
        S i j*(C.ambientPairError+C.diagonalLabelError) := by
  intro f
  by_cases hij : i < j
  · let e : UpperEdge n := ⟨(i,j),hij⟩
    have hMP := coupledMatrixSample_pair_measurePreserving C e
    have hU := memLp_norm_square_integrable C.U_difference_memLp
    have he : f = (fun x => S i j*‖P.U (x.2 e).1-P.U (x.2 e).2‖^2) := by
      funext x
      simp only [f,reciprocalMatrix,hij,dif_pos,coupledMatrixSampleLeft,coupledMatrixSampleRight,
        ← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hS i j),e]
    rw [he]
    refine ⟨(hMP.integrable_comp_of_integrable hU).const_mul _,?_⟩
    rw [integral_const_mul,integral_comp_measurePreserving hMP hU.aestronglyMeasurable]
    apply mul_le_mul_of_nonneg_left _ (hS i j)
    change C.UError ≤ C.ambientPairError+C.diagonalLabelError
    unfold StarSupportCoupling.ambientPairError
    linarith [C.VError_nonneg,C.pairProductError_nonneg,C.diagonalLabelError_nonneg]
  · by_cases hji : j < i
    · let e : UpperEdge n := ⟨(j,i),hji⟩
      have hMP := coupledMatrixSample_pair_measurePreserving C e
      have hV := memLp_norm_square_integrable C.V_difference_memLp
      have he : f = (fun x => S i j*‖P.V (x.2 e).1-P.V (x.2 e).2‖^2) := by
        funext x
        simp only [f,reciprocalMatrix,hij,hji,dif_neg,dif_pos,coupledMatrixSampleLeft,coupledMatrixSampleRight,
          ← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hS i j),dite_false,dite_true,e]
      rw [he]
      refine ⟨(hMP.integrable_comp_of_integrable hV).const_mul _,?_⟩
      rw [integral_const_mul,integral_comp_measurePreserving hMP hV.aestronglyMeasurable]
      apply mul_le_mul_of_nonneg_left _ (hS i j)
      change C.VError ≤ C.ambientPairError+C.diagonalLabelError
      unfold StarSupportCoupling.ambientPairError
      linarith [C.UError_nonneg,C.pairProductError_nonneg,C.diagonalLabelError_nonneg]
    · have hMP := coupledMatrixSample_diagonal_measurePreserving C i
      have hD := memLp_norm_square_integrable C.label_difference_memLp
      have he : f = (fun x => S i j*‖D.label (x.1 i).1-D.label (x.1 i).2‖^2) := by
        funext x
        simp only [f,reciprocalMatrix,hij,hji,dif_neg,coupledMatrixSampleLeft,coupledMatrixSampleRight,
          ← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hS i j),dite_false,dite_true]
      rw [he]
      refine ⟨(hMP.integrable_comp_of_integrable hD).const_mul _,?_⟩
      rw [integral_const_mul,integral_comp_measurePreserving hMP hD.aestronglyMeasurable]
      apply mul_le_mul_of_nonneg_left _ (hS i j)
      change C.diagonalLabelError ≤ C.ambientPairError+C.diagonalLabelError
      exact le_add_of_nonneg_left C.ambientPairError_nonneg

theorem coupledReciprocal_frobenius_square_bound {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) {n : ℕ} (S : Profile (Fin n)) (hS : SymmetricStochastic S) :
    let f := fun x : CoupledMatrixSamples P D n => matrixFrobeniusSq
      (reciprocalMatrix P D S (coupledMatrixSampleLeft x)-
        reciprocalMatrix P D S (coupledMatrixSampleRight x))
    Integrable f (coupledMatrixSampleMeasure C n) ∧
      (∫ x, f x ∂coupledMatrixSampleMeasure C n) ≤
        (n:ℝ)*(C.ambientPairError+C.diagonalLabelError) := by
  intro f
  have hi := fun i j => (coupledReciprocal_entry_square_bound C S hS.nonneg i j).1
  have hf : f = (fun x => ∑ i, ∑ j,
      ‖reciprocalMatrix P D S (coupledMatrixSampleLeft x) i j-
        reciprocalMatrix P D S (coupledMatrixSampleRight x) i j‖^2) := rfl
  rw [hf]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, S i j*(C.ambientPairError+C.diagonalLabelError) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        (coupledReciprocal_entry_square_bound C S hS.nonneg i j).2))
    _ = _ := by
      simp only [← Finset.sum_mul,hS.row_sum,one_mul,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end EllipticLaw
