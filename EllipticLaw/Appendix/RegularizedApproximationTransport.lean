module

public import EllipticLaw.Appendix.CoupledMatrixSampling
public import EllipticLaw.Appendix.RegularizedLogDetTransport
public import EllipticLaw.Appendix.BoundedMatrixTransport
public import EllipticLaw.Appendix.ExpectedPotentialFromHeightTrace

/-! # Dimension independent regularized-potential transport to the bounded approximations -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def regularizedApproximationTransportRate (P : PairLaw) (D : DiagonalLaw) (η : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt ((P.approximationDistance m^2+D.approximationDistance m^2)/(4*η^2))

theorem regularizedApproximationTransportRate_tendsto (P : PairLaw) (D : DiagonalLaw) (η : ℝ) :
    Tendsto (regularizedApproximationTransportRate P D η) atTop (nhds 0) := by
  have h := ((P.approximationDistance_tendsto.pow 2).add
    (D.approximationDistance_tendsto.pow 2)).div_const (4*η^2) |>.sqrt
  simpa only [regularizedApproximationTransportRate,zero_pow (by decide : 2≠0),
    zero_add,zero_div,Real.sqrt_zero] using! h

theorem boundedApproximation_expectedRegularizedPotential_transport (P : PairLaw) (D : DiagonalLaw)
    (m : ℕ) {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : SymmetricStochastic S)
    (z : ℂ) {η : ℝ} (hη : 0 < η) :
    |(∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix (P.boundedApproximation m)
        (D.boundedApproximation m) S w) η
        ∂sampleMeasure (P.boundedApproximation m) (D.boundedApproximation m) n)-
      (∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η
        ∂sampleMeasure P D n)| ≤ regularizedApproximationTransportRate P D η m := by
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let C := boundedStarSupportCoupling P D m
  let μ := coupledMatrixSampleMeasure C n
  let Q := P.boundedApproximation m
  let E := D.boundedApproximation m
  let X : CoupledMatrixSamples P D n → Matrix (Fin n) (Fin n) ℂ := fun x =>
    Matrix.scalar (Fin n) z-reciprocalMatrix P D S (coupledMatrixSampleLeft x)
  let Y : CoupledMatrixSamples P D n → Matrix (Fin n) (Fin n) ℂ := fun x =>
    Matrix.scalar (Fin n) z-reciprocalMatrix Q E S (coupledMatrixSampleRight x)
  have hL := coupledMatrixSampleLeft_measurePreserving C n
  have hR : MeasurePreserving coupledMatrixSampleRight μ (sampleMeasure Q E n) :=
    coupledMatrixSampleRight_measurePreserving C n
  have hmX : Measurable X := measurable_const.sub
    ((reciprocalMatrix_continuous P D S).measurable.comp hL.measurable)
  have hmY : Measurable Y := measurable_const.sub
    ((reciprocalMatrix_continuous Q E S).measurable.comp hR.measurable)
  have hiX := hL.integrable_comp_of_integrable
    (characteristicShift_frobeniusSq_integrable (sampleMeasure P D n) (reciprocalMatrix P D S)
      (reciprocalMatrix_continuous P D S).measurable
      (reciprocalMatrix_frobeniusSq_integrable P D S hS.nonneg) z)
  have hiY := hR.integrable_comp_of_integrable
    (characteristicShift_frobeniusSq_integrable (sampleMeasure Q E n) (reciprocalMatrix Q E S)
      (reciprocalMatrix_continuous Q E S).measurable
      (reciprocalMatrix_frobeniusSq_integrable Q E S hS.nonneg) z)
  have hf := coupledReciprocal_frobenius_square_bound C S hS
  have he : (fun x => matrixFrobeniusSq (Y x-X x)) =
      (fun x => matrixFrobeniusSq (reciprocalMatrix P D S (coupledMatrixSampleLeft x)-
        reciprocalMatrix P D S (coupledMatrixSampleRight x))) := by
    funext x
    congr 1
    change (Matrix.scalar (Fin n) z-reciprocalMatrix P D S (coupledMatrixSampleRight x))-
      (Matrix.scalar (Fin n) z-reciprocalMatrix P D S (coupledMatrixSampleLeft x)) = _
    abel
  have hiD : Integrable (fun x => matrixFrobeniusSq (Y x-X x)) μ := by rw [he]; exact hf.1
  have hh := expected_regularizedLogDet_transport μ X Y hmX hmY hiX hiY hiD hη
  have hml : Measurable (fun w => regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η) :=
    (contDiff_regularizedLogDet (ι := Fin n) 1 hη).continuous.measurable.comp
      (continuous_const.sub (reciprocalMatrix_continuous P D S)).measurable
  have hmr : Measurable (fun w => regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix Q E S w) η) :=
    (contDiff_regularizedLogDet (ι := Fin n) 1 hη).continuous.measurable.comp
      (continuous_const.sub (reciprocalMatrix_continuous Q E S)).measurable
  have hmeanL : (∫ x, regularizedLogDet (X x) η ∂μ) =
      ∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η ∂sampleMeasure P D n :=
    integral_comp_measurePreserving hL hml.aestronglyMeasurable
  have hmeanR : (∫ x, regularizedLogDet (Y x) η ∂μ) =
      ∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix Q E S w) η ∂sampleMeasure Q E n :=
    integral_comp_measurePreserving hR hmr.aestronglyMeasurable
  rw [hmeanL,hmeanR] at hh
  apply hh.trans
  apply Real.sqrt_le_sqrt
  rw [he,Fintype.card_fin]
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ((n:ℝ)*(C.ambientPairError+C.diagonalLabelError))/(4*η^2*n) :=
      div_le_div_of_nonneg_right hf.2 (by positivity)
    _ = (C.pairDistance^2+C.diagonalDistance^2)/(4*η^2) := by
      rw [C.pairDistance_sq,C.diagonalDistance_sq]
      field_simp
    _ = _ := rfl

end EllipticLaw
