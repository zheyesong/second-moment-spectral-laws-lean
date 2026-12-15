module

public import EllipticLaw.Appendix.HeterogeneousLocalSecondMoment
public import EllipticLaw.Appendix.HeterogeneousCrossSecondMoment

/-! # A common second-moment bound for every real projected star -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_realStar_secondMoment_uniform (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B0 M →
      Integrable (fun x => c.eval x^2) (Measure.pi ((heterogeneousBlockMeasure F))) ∧
      (∫ x, c.eval x^2 ∂(Measure.pi ((heterogeneousBlockMeasure F)))) ≤ V*c.energy := by
  obtain ⟨Vl,hVl,hLocal⟩ := heterogeneous_realStar_local_secondMoment_uniform P D B0 hM
  obtain ⟨Vc,hVc,hCross⟩ := heterogeneous_realStar_cross_secondMoment_uniform P D
  let V := 2*max Vl Vc
  have hV : 0 < V := mul_pos (by norm_num) (hVl.trans_le (le_max_left _ _))
  refine ⟨V,hV,?_⟩
  intro ι _ _ c F hF
  let μ := Measure.pi ((heterogeneousBlockMeasure F))
  obtain ⟨hli,hlb⟩ := hLocal c F hF
  obtain ⟨hci,hcb⟩ := hCross c F
  have hLm : Measurable c.localEval := by
    have hFn := c.blockFunction_measurable
    unfold RealStarCoefficients.localEval
    fun_prop
  have hCm : Measurable c.crossEval := by unfold RealStarCoefficients.crossEval; fun_prop
  have hLmem : MemLp c.localEval 2 μ := (memLp_two_iff_integrable_sq hLm.aestronglyMeasurable).mpr hli
  have hCmem : MemLp c.crossEval 2 μ := (memLp_two_iff_integrable_sq hCm.aestronglyMeasurable).mpr hci
  have hi : Integrable (fun x => c.eval x^2) μ :=
    (memLp_two_iff_integrable_sq (hLm.add hCm).aestronglyMeasurable).mp (hLmem.add hCmem)
  refine ⟨hi,?_⟩
  have hPt (x) : c.eval x^2 ≤ 2*c.localEval x^2+2*c.crossEval x^2 := by
    change (c.localEval x+c.crossEval x)^2 ≤ _
    nlinarith [sq_nonneg (c.localEval x-c.crossEval x)]
  have hlV : Vl*c.localEnergy ≤ max Vl Vc*c.localEnergy :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) c.localEnergy_nonneg
  have hcV : Vc*c.crossEnergy ≤ max Vl Vc*c.crossEnergy :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) c.crossEnergy_nonneg
  calc
    _ ≤ ∫ x, 2*c.localEval x^2+2*c.crossEval x^2 ∂μ :=
      integral_mono hi ((hli.const_mul 2).add (hci.const_mul 2)) hPt
    _ = 2*(∫ x, c.localEval x^2 ∂μ)+2*(∫ x, c.crossEval x^2 ∂μ) := by
      rw [integral_add (hli.const_mul 2) (hci.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ V*c.energy := by dsimp [V,RealStarCoefficients.energy]; nlinarith

end EllipticLaw
