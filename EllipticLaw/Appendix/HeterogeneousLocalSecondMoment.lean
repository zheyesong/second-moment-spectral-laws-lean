module

public import EllipticLaw.Appendix.HeterogeneousLocalConcentration
public import EllipticLaw.Appendix.RealStarLocalSecondMoment
public import EllipticLaw.Appendix.StarLawFamily
public import Mathlib.Probability.Moments.Variance

/-! # Uniform second moments of the centered independent local part -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_realStar_local_secondMoment_uniform (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B M →
      Integrable (fun x => c.localEval x^2) (Measure.pi ((heterogeneousBlockMeasure F))) ∧
      (∫ x, c.localEval x^2 ∂(Measure.pi ((heterogeneousBlockMeasure F)))) ≤ V*c.localEnergy := by
  obtain ⟨Cp,Vp,hCp,hVp,hPair,hPairSB⟩ := supportLaw_projectedPair_uniform P D B hM
  obtain ⟨Cd,Vd,hCd,hVd,hDiag,hDiagSB⟩ := supportLaw_projectedDiagonal_uniform_of_density P D B
  let V := max Vp Vd
  refine ⟨V,hVp.trans_le (le_max_left _ _),?_⟩
  intro ι _ _ c F hF
  let ν := (heterogeneousBlockMeasure F)
  let μ := Measure.pi ν
  let q := c.blockFunction
  have hBi (b : Option ι) : Integrable (fun y => q b y^2) (ν b) := by
    cases b with
    | none => exact (hDiag (F none) hF.1 c.diagonal).1
    | some j => exact (hPair ((F (some j)).withDiagonal (F none)) (heterogeneous_pair_diagonal_envelope F hF j) (c.linear j) (c.quadratic j)).1
  have hMem (b : Option ι) : MemLp (q b) 2 (ν b) :=
    (memLp_two_iff_integrable_sq (c.blockFunction_measurable b).aestronglyMeasurable).mpr (hBi b)
  have hMean (b : Option ι) : (∫ y, q b y ∂ν b) = 0 := by
    exact c.blockFunction_centered (F b) b
  have hSumMem : MemLp c.localEval 2 μ := memLp_finsetSum _
    (fun b _ => (hMem b).comp_measurePreserving (measurePreserving_eval ν b))
  have hSumMean : (∫ x, c.localEval x ∂μ) = 0 := by
    change (∫ x, ∑ b, q b (x b) ∂μ) = 0
    have hInt (b : Option ι) : Integrable (fun x : (b : Option ι) → starBlockCoordinates P D b => q b (x b)) μ :=
      ((hMem b).comp_measurePreserving (measurePreserving_eval ν b)).integrable (by norm_num)
    rw [integral_finsetSum _ (fun b _ => hInt b)]
    apply Finset.sum_eq_zero
    intro b _
    rw [integral_comp_measurePreserving (measurePreserving_eval ν b) (hMem b).aestronglyMeasurable,hMean]
  have hEq : (∫ x, c.localEval x^2 ∂μ) = ∑ b, ∫ y, q b y^2 ∂ν b := by
    have heq : (∑ b, fun x : (b : Option ι) → starBlockCoordinates P D b => q b (x b)) = c.localEval := by
      funext x
      simp only [Finset.sum_apply]
      rfl
    have hv : variance c.localEval μ = ∑ b, variance (q b) (ν b) := by
      rw [← heq]
      exact variance_sum_pi hMem
    rw [variance_eq_integral hSumMem.aemeasurable,hSumMean] at hv
    simp only [sub_zero] at hv
    simp_rw [variance_eq_integral (hMem _).aemeasurable,hMean,sub_zero] at hv
    exact hv
  refine ⟨(memLp_two_iff_integrable_sq hSumMem.aestronglyMeasurable).mp hSumMem,?_⟩
  rw [hEq]
  calc
    _ ≤ ∑ b, V*c.blockEnergy b := by
      apply Finset.sum_le_sum
      intro b _
      cases b with
      | none => exact (hDiag (F none) hF.1 c.diagonal).2.trans (mul_le_mul_of_nonneg_right (le_max_right Vp Vd) (c.blockEnergy_nonneg none))
      | some j =>
          exact (hPair ((F (some j)).withDiagonal (F none)) (heterogeneous_pair_diagonal_envelope F hF j) (c.linear j) (c.quadratic j)).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left Vp Vd) (c.blockEnergy_nonneg (some j)))
    _ = V*c.localEnergy := by rw [← Finset.mul_sum]; rfl

end EllipticLaw
