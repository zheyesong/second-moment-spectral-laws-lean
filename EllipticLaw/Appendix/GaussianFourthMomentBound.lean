module

public import EllipticLaw.Appendix.CenteredGaussianConcentration
public import EllipticLaw.Appendix.MatrixGradientComposition
public import EllipticLaw.Appendix.DeterminantPressureComparison

/-! # The Gaussian finite fourth-moment estimate, at every spectral shift -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem gaussian_regularized_fourthMoment_exp_bound_of_input {d n : ℕ} (hn : 0 < n)
    (μ : Measure (Coordinates d)) [IsGaussian μ] {C K ε η : ℝ}
    (hC : 0 ≤ C) (hμ : HasCenteredQuadraticBound μ C)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hη : 0 < η)
    {X : Coordinates d → Matrix (Fin n) (Fin n) ℂ} (hX : ContDiff ℝ 1 X) (z : ℂ)
    (hinput : ∀ x h : Coordinates d, matrixFrobeniusSq (fderiv ℝ X x h) ≤ K*ε*‖h‖^2) :
    Integrable (fun x => ‖characteristicDeterminant (X x) z‖^4) μ ∧
      (∫ x, ‖characteristicDeterminant (X x) z‖^4 ∂μ) ≤
        Real.exp ((n:ℝ)*(4*(∫ x, regularizedLogDet (Matrix.scalar (Fin n) z-X x) η ∂μ)+
          48*C*K*ε/η^2)) := by
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  let R : Coordinates d → ℝ := fun x => regularizedLogDet (Matrix.scalar (Fin n) z-X x) η
  let G := K*ε/(4*η^2*n)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hR : ContDiff ℝ 1 R := (contDiff_regularizedLogDet (ι := Fin n) 1 hη).comp
    (contDiff_const.sub hX)
  have hg (x : Coordinates d) : ‖fderiv ℝ R x‖^2 ≤ G :=
    regularizedLogDet_input_gradient_bound hn hX z hη hK hε x (hinput x)
  have hh := centeredGaussian_log_mgf_square_bound μ hC hμ hG hR hg (4*(n:ℝ))
  have hdom (x : Coordinates d) : ‖characteristicDeterminant (X x) z‖^4 ≤
      Real.exp ((4*(n:ℝ))*R x) := by
    have h := det_norm_le_exp_regularizedLogDet (Matrix.scalar (Fin n) z-X x) hη
    have h' : ‖characteristicDeterminant (X x) z‖ ≤ Real.exp ((n:ℝ)*R x) := by
      simpa only [Fintype.card_fin,characteristicDeterminant,R] using! h
    have hp := pow_le_pow_left₀ (norm_nonneg _) h' 4
    rw [← Real.exp_nat_mul] at hp
    convert! hp using 1 <;> congr 1 <;> ring
  have hi : Integrable (fun x => ‖characteristicDeterminant (X x) z‖^4) μ :=
    hh.1.mono_nonneg
      ((continuous_const.sub hX.continuous).matrix_det.norm.pow 4).aestronglyMeasurable
      (ae_of_all _ (fun x => pow_nonneg (norm_nonneg _) _)) (ae_of_all _ hdom)
  refine ⟨hi,?_⟩
  have hb := integral_mono hi hh.1 hdom
  have he := Real.exp_le_exp.mpr hh.2
  rw [Real.exp_log (mgf_pos hh.1)] at he
  apply (hb.trans he).trans_eq
  congr 1
  dsimp only [G]
  field_simp
  <;> ring

theorem reciprocal_gaussian_fourthMoment_regularized_exp_bound (P : PairLaw) (D : DiagonalLaw)
    [IsGaussian P.law] [IsGaussian D.law]
    {n : ℕ} (hn : 0 < n) (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j)
    {ε η : ℝ} (hε : 0 ≤ ε) (hb : ∀ i j, S i j ≤ ε) (hη : 0 < η) (z : ℂ) :
    Integrable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖^4)
      (sampleMeasure P D n) ∧
    fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z ≤
      Real.exp ((n:ℝ)*(4*(∫ w, regularizedLogDet
        (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η ∂sampleMeasure P D n)+
          96*matrixGaussianCovarianceBound P D*supportForwardConstant P D*ε/η^2)) := by
  let L := (euclideanReciprocalMatrixLinear P D S).toContinuousLinearMap
  let μ := matrixCoordinateLaw P D n
  have hi (x h : Coordinates (matrixEuclideanDimension P D n)) :
      matrixFrobeniusSq (fderiv ℝ (fun y => L y) x h) ≤
        (2*supportForwardConstant P D)*ε*‖h‖^2 := by
    rw [L.fderiv]
    exact euclideanReciprocalMatrix_energy P D S hS hε hb h
  have hh := gaussian_regularized_fourthMoment_exp_bound_of_input hn μ
    (matrixGaussianCovarianceBound_nonneg P D) (matrixCoordinateLaw_gaussian_quadratic_bound P D n)
    (mul_nonneg (by norm_num) (supportForwardConstant_pos P D).le) hε hη L.contDiff z hi
  have hMP := euclideanMatrixSample_measurePreserving P D n
  have hm : Measurable (fun w => ‖characteristicDeterminant (reciprocalMatrix P D S w) z‖^4) :=
    (reciprocalDeterminant_continuous P D S z).measurable.norm.pow_const 4
  have hmoment : (∫ x, ‖characteristicDeterminant (L x) z‖^4 ∂μ) =
      fourthMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z :=
    integral_comp_measurePreserving hMP hm.aestronglyMeasurable
  have hRm : Measurable (fun w => regularizedLogDet
      (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η) :=
    (contDiff_regularizedLogDet (ι := Fin n) 1 hη).continuous.measurable.comp
      (continuous_const.sub (reciprocalMatrix_continuous P D S)).measurable
  have hmean : (∫ x, regularizedLogDet (Matrix.scalar (Fin n) z-L x) η ∂μ) =
      (∫ w, regularizedLogDet (Matrix.scalar (Fin n) z-reciprocalMatrix P D S w) η ∂sampleMeasure P D n) :=
    integral_comp_measurePreserving hMP hRm.aestronglyMeasurable
  refine ⟨(hMP.integrable_comp hm.aestronglyMeasurable).mp hh.1,?_⟩
  rw [hmoment,hmean] at hh
  convert! hh.2 using 1 <;> congr 1 <;> ring

end EllipticLaw
