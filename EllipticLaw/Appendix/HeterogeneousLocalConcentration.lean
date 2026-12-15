module

public import EllipticLaw.Appendix.RealStarCoefficients
public import EllipticLaw.Appendix.HeterogeneousStarLaw
public import EllipticLaw.Appendix.SupportDiagonalDensityBounds
public import EllipticLaw.Appendix.WeightedCoefficientEnergySmallBall

/-! # The independent local part of a real projected star has exponent 1/7 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_realStar_local_powerSmallBall (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B M → 0 < c.localEnergy → ∀ w : ℂ,
      HasPowerSmallBall (Measure.pi ((heterogeneousBlockMeasure F)))
        (fun x => (c.localEval x:ℂ)/(Real.sqrt c.localEnergy:ℂ)-w) A (1/7) := by
  obtain ⟨Cp,Vp,hCp,hVp,hPairVar,hPairSB⟩ := supportLaw_projectedPair_uniform P D B hM
  obtain ⟨Cd,Vd,hCd,hVd,hDiagVar,hDiagSB⟩ := supportLaw_projectedDiagonal_uniform_of_density P D B
  let C := max Cp Cd
  let V := max Vp Vd
  have hC : 0 ≤ C := hCp.le.trans (le_max_left _ _)
  have hV : 0 ≤ V := hVp.le.trans (le_max_left _ _)
  obtain ⟨A,hA,hWeighted⟩ := weighted_coefficient_energy_powerSmallBall (α := 1/6) hC hV (by norm_num)
  norm_num only [show ((1/6:ℝ)/(1+1/6)) = 1/7 by norm_num] at hWeighted
  refine ⟨A,hA,?_⟩
  intro ι _ _ c F hF hE w
  have hFn := c.blockFunction_measurable
  have hBi : ∀ b : Option ι, Integrable (fun y => c.blockFunction b y^2) ((heterogeneousBlockMeasure F) b) := by
    intro b
    cases b with
    | none => exact (hDiagVar (F none) hF.1 c.diagonal).1
    | some j => exact (hPairVar ((F (some j)).withDiagonal (F none)) (heterogeneous_pair_diagonal_envelope F hF j) (c.linear j) (c.quadratic j)).1
  have hBv : ∀ b : Option ι,
      (∫ y, c.blockFunction b y^2 ∂((heterogeneousBlockMeasure F) b)) ≤ V*c.blockEnergy b := by
    intro b
    cases b with
    | none =>
      exact (hDiagVar (F none) hF.1 c.diagonal).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right Vp Vd) (realRowEnergy_nonneg _))
    | some j =>
      exact (hPairVar ((F (some j)).withDiagonal (F none)) (heterogeneous_pair_diagonal_envelope F hF j) (c.linear j) (c.quadratic j)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left Vp Vd) (c.blockEnergy_nonneg (some j)))
  have hBs : ∀ b : Option ι, 0 < c.blockEnergy b → ∀ z : ℂ,
      HasPowerSmallBall ((heterogeneousBlockMeasure F) b)
        (fun y => (c.blockFunction b y:ℂ)/(Real.sqrt (c.blockEnergy b):ℂ)-z) C (1/6) := by
    intro b hb z
    cases b with
    | none => exact (hDiagSB (F none) hF.1 c.diagonal hb z).mono_constant (le_max_right Cp Cd)
    | some j => exact (hPairSB ((F (some j)).withDiagonal (F none)) (heterogeneous_pair_diagonal_envelope F hF j) (c.linear j) (c.quadratic j) hb z).mono_constant (le_max_left Cp Cd)
  let ν := (heterogeneousBlockMeasure F)
  let μ := Measure.pi ν
  let q := fun b (x : (b : Option ι) → starBlockCoordinates P D b) => c.blockFunction b (x b)
  have hq : ∀ b, Measurable (q b) := fun b => (hFn b).comp (measurable_pi_apply b)
  have hi : iIndepFun q μ := iIndepFun_pi (fun b => (hFn b).aemeasurable)
  have hqi : ∀ b, Integrable (fun x => q b x^2) μ := fun b =>
    (measurePreserving_eval ν b).integrable_comp_of_integrable (hBi b)
  have hqm : ∀ b, (∫ x, q b x^2 ∂μ) ≤ V*c.blockEnergy b := by
    intro b
    have hh := hBv b
    change (∫ y, c.blockFunction b y^2 ∂(ν b)) ≤ V*c.blockEnergy b at hh
    rw [← (measurePreserving_eval ν b).map_eq,integral_map
      (measurable_pi_apply b).aemeasurable ((hFn b).pow_const 2).aestronglyMeasurable] at hh
    exact hh
  have hSB : ∀ b, 0 < c.blockEnergy b → ∀ z : ℂ,
      HasPowerSmallBall μ (fun x => (q b x:ℂ)/(Real.sqrt (c.blockEnergy b):ℂ)-z) C (1/6) := by
    intro b hb z
    have hf : Measurable (fun y : starBlockCoordinates P D b =>
        (c.blockFunction b y:ℂ)/(Real.sqrt (c.blockEnergy b):ℂ)-z) := by fun_prop
    exact (hBs b hb z).comp_measurePreserving hf (measurePreserving_eval ν b)
  have hh := hWeighted μ q hq hi c.blockEnergy c.blockEnergy_nonneg
    (fun b hb x => c.blockFunction_zero b hb (x b)) hqi hqm hSB hE w
  exact hh

end EllipticLaw
