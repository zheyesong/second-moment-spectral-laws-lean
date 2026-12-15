module

public import EllipticLaw.Appendix.HeterogeneousSmallCross
public import EllipticLaw.Appendix.HeterogeneousLargeCross
public import EllipticLaw.Appendix.RealStarScaling

/-! # Uniform real projected star small balls in the exact nonconstant coefficient scale -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem heterogeneous_realStar_unit_smallBall (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B0 M → c.energy = 1 →
      ∀ w s : ℝ, 0 < s → s < 1 →
      (Measure.pi ((heterogeneousBlockMeasure F))).real {x | |c.eval x-w| ≤ s} ≤ C*s^(1/24:ℝ) := by
  obtain ⟨A,hA,hSmall⟩ := heterogeneous_realStar_small_cross_probability P D B0 hM
  obtain ⟨B,hB,hLarge⟩ := heterogeneous_realStar_large_cross_probability P D B0 M
  refine ⟨max (max A B) 1,le_max_right _ _,?_⟩
  intro ι _ _ c F hF hE w s hs hs1
  by_cases hCross : c.crossEnergy ≤ s^(2/3:ℝ)
  · exact (hSmall c F hF hE w s hs hs1 hCross).trans
      (mul_le_mul_of_nonneg_right ((le_max_left A B).trans (le_max_left _ _)) (Real.rpow_nonneg hs.le _))
  · exact (hLarge c F hF w s hs (le_of_not_ge hCross)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right A B).trans (le_max_left _ _)) (Real.rpow_nonneg hs.le _))

theorem heterogeneous_realStar_normalized_smallBall (P : PairLaw) (D : DiagonalLaw)
    (B0 : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (F : HeterogeneousStarLaw P D ι), HasHeterogeneousStarEnvelope F B0 M → 0 < c.energy → ∀ w : ℂ,
      HasPowerSmallBall (Measure.pi ((heterogeneousBlockMeasure F)))
        (fun x => (c.eval x:ℂ)/(Real.sqrt c.energy:ℂ)-w) C (1/24) := by
  obtain ⟨C,hC,hUnit⟩ := heterogeneous_realStar_unit_smallBall P D B0 hM
  refine ⟨C,hC,?_⟩
  intro ι _ _ c F hF hE w s hs hs1
  let B := Real.sqrt c.energy
  have hB : 0 < B := Real.sqrt_pos.mpr hE
  have hB2 : B^2 = c.energy := Real.sq_sqrt hE.le
  have hOne : (c.scale (1/B)).energy = 1 := by
    rw [c.energy_scale,← hB2]
    field_simp
  have hh := hUnit (c.scale (1/B)) F hF hOne w.re s hs hs1
  have hSub : {x | ‖(c.eval x:ℂ)/(B:ℂ)-w‖ ≤ s} ⊆
      {x | |(c.scale (1/B)).eval x-w.re| ≤ s} := by
    intro x hx
    change ‖(c.eval x:ℂ)/(B:ℂ)-w‖ ≤ s at hx
    change |(c.scale (1/B)).eval x-w.re| ≤ s
    rw [c.eval_scale,one_div_mul_eq_div]
    have hr : ((c.eval x:ℂ)/(B:ℂ)-w).re = c.eval x/B-w.re := by
      rw [← Complex.ofReal_div,Complex.sub_re,Complex.ofReal_re]
    rw [← hr]
    exact (Complex.abs_re_le_norm _).trans hx
  rw [← ofReal_measureReal (μ := Measure.pi ((heterogeneousBlockMeasure F)))
    (s := {x | ‖(c.eval x:ℂ)/(Real.sqrt c.energy:ℂ)-w‖ ≤ s})]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hSub).trans hh)

end EllipticLaw
