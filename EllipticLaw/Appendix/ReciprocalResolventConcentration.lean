module

public import EllipticLaw.Appendix.ResolventConcentration
public import EllipticLaw.Appendix.ReciprocalFourthMomentBound
public import EllipticLaw.Appendix.Hermitization

/-! # Resolvent concentration for the actual bounded reciprocal matrix law -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def euclideanHermitizedMatrix (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) (x : Coordinates (matrixEuclideanDimension P D n)) :=
  hermitization (Matrix.scalar (Fin n) z - euclideanReciprocalMatrixLinear P D S x)

theorem euclideanHermitizedMatrix_contDiff (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) : ContDiff ℝ 1 (euclideanHermitizedMatrix P D S z) := by
  exact hermitizationLinear.toContinuousLinearMap.contDiff.comp
    (contDiff_const.sub (euclideanReciprocalMatrixLinear P D S).toContinuousLinearMap.contDiff)

theorem euclideanHermitizedMatrix_input_energy (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) {ε : ℝ}
    (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε) (z : ℂ)
    (x v : Coordinates (matrixEuclideanDimension P D n)) :
    matrixFrobeniusSq (fderiv ℝ (euclideanHermitizedMatrix P D S z) x v) ≤
      (4 * supportForwardConstant P D)*ε*‖v‖^2 := by
  let L := (euclideanReciprocalMatrixLinear P D S).toContinuousLinearMap
  let HL := (hermitizationLinear (ι := Fin n)).toContinuousLinearMap
  have hd := HL.hasFDerivAt.comp x ((hasFDerivAt_const (Matrix.scalar (Fin n) z) x).sub L.hasFDerivAt)
  have he : fderiv ℝ (euclideanHermitizedMatrix P D S z) x v = hermitization (-(L v)) := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.zero_apply,zero_sub,euclideanHermitizedMatrix,HL,L] using!
      congrArg (fun T => T v) hd.fderiv
  rw [he,hermitization_frobeniusSq,matrixFrobeniusSq_neg]
  have hh := mul_le_mul_of_nonneg_left (euclideanReciprocalMatrix_energy P D S hS hε hbound v)
    (show 0 ≤ (2:ℝ) by norm_num)
  exact hh.trans_eq (by ring)

theorem reciprocal_resolvent_entry_meanDeviation (P : PairLaw) (D : DiagonalLaw)
    {BP BD CP CD : ℝ} (hP : ∀ᵐ x ∂P.law, ‖x‖ ≤ BP) (hD : ∀ᵐ x ∂D.law, ‖x‖ ≤ BD)
    (hLP : HasLogSobolev P.law CP) (hLD : HasLogSobolev D.law CD)
    {n : ℕ} (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ i j, S i j ≤ ε)
    (z : ℂ) {ξ : ℂ} (hξ : 0 < ξ.im) (i j : Fin n ⊕ Fin n) :
    (∫ w, ‖hermitianResolvent
        (hermitization (Matrix.scalar (Fin n) z - reciprocalMatrix P D S w)) ξ i j -
      ∫ u, hermitianResolvent
        (hermitization (Matrix.scalar (Fin n) z - reciprocalMatrix P D S u)) ξ i j
          ∂sampleMeasure P D n‖ ∂sampleMeasure P D n) ≤
      2 * resolventConcentrationConstant (max CP CD) *
        Real.sqrt ((4*supportForwardConstant P D)*ε/ξ.im^4) := by
  obtain ⟨B,hB⟩ := matrixCoordinateLaw_ae_norm_bounded P D hP hD n
  have hLS := matrixCoordinateLaw_logSobolev P D hP hD hLP hLD n
  have hh := resolvent_entry_meanDeviation (matrixCoordinateLaw P D n) hB hLS
    (euclideanHermitizedMatrix P D S z) (euclideanHermitizedMatrix_contDiff P D S z)
    (fun x => hermitization_isHermitian _) hξ i j
    (mul_nonneg (by norm_num) (supportForwardConstant_pos P D).le) hε
    (euclideanHermitizedMatrix_input_energy P D S hS hε hbound z)
  let F : SampleSpace P D n → ℂ := fun w => hermitianResolvent
    (hermitization (Matrix.scalar (Fin n) z - reciprocalMatrix P D S w)) ξ i j
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have hA : ContinuousAt (fun u : SampleSpace P D n =>
        hermitization (Matrix.scalar (Fin n) z - reciprocalMatrix P D S u)) w :=
      hermitizationLinear.toContinuousLinearMap.continuous.continuousAt.comp
        ((continuous_const.sub (reciprocalMatrix_continuous P D S)).continuousAt)
    have hR := (contDiffAt_hermitianResolvent_matrix
      (hermitization (Matrix.scalar (Fin n) z - reciprocalMatrix P D S w))
      (hermitization_isHermitian _) hξ.ne' 1).continuousAt
    have he := (matrixEntryCLM i j).continuous.continuousAt.comp
      (hR.comp_of_eq hA rfl)
    simpa only [F,Function.comp_def,matrixEntryCLM_apply] using! he
  have hMP := euclideanMatrixSample_measurePreserving P D n
  have hmean := integral_comp_measurePreserving hMP hF.measurable.aestronglyMeasurable
  have hdev := integral_comp_measurePreserving hMP
    (g := fun w => ‖F w - ∫ u, F u ∂sampleMeasure P D n‖)
    ((hF.sub continuous_const).norm.measurable.aestronglyMeasurable)
  change (∫ x, ‖F (euclideanMatrixSample P D n x) -
    ∫ y, F (euclideanMatrixSample P D n y) ∂matrixCoordinateLaw P D n‖
      ∂matrixCoordinateLaw P D n) ≤ _ at hh
  rw [hmean,hdev] at hh
  exact hh

end EllipticLaw
