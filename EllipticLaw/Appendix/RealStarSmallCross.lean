module

public import EllipticLaw.Appendix.RealStarLocalConcentration
public import EllipticLaw.Appendix.RealStarCrossSecondMoment

/-! # The small-cross case of the star small-ball estimate -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem function_abs_tail_square_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hi : Integrable (fun x => f x^2) μ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {x | δ < |f x|} ≤ (∫ x, f x^2 ∂μ)/δ^2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg (f x)) hi (δ^2)
  have hsub : {x | δ < |f x|} ⊆ {x | δ^2 ≤ f x^2} := by
    intro x hx
    change δ < |f x| at hx
    change δ^2 ≤ f x^2
    nlinarith [sq_abs (f x),abs_nonneg (f x)]
  have hh := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (sq_nonneg δ)
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
  nlinarith

theorem realStar_small_cross_probability (P : PairLaw) (D : DiagonalLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (m : Option ℕ), c.energy = 1 →
      ∀ w s : ℝ, 0 < s → s < 1 → c.crossEnergy ≤ s^(2/3:ℝ) →
      (Measure.pi (realStarBlockLawFamily P D m)).real {x | |c.eval x-w| ≤ s} ≤ C*s^(1/24:ℝ) := by
  obtain ⟨A,hA,hLocal⟩ := realStar_local_powerSmallBall P D
  obtain ⟨V,hV,hCross⟩ := realStar_cross_secondMoment_uniform P D
  let A0 := max A 1
  have hA01 : 1 ≤ A0 := le_max_right _ _
  have hA0 : 0 < A0 := lt_of_lt_of_le zero_lt_one hA01
  let C := A0*4^(1/7:ℝ)+V+4
  have hC : 0 < C := by dsimp [C]; positivity
  have h4C : 4 ≤ C := by
    have hh : 0 ≤ A0*4^(1/7:ℝ) := by positivity
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro ι _ _ c m hEnergy w s hs hs1 hSmall
  let μ := Measure.pi (realStarBlockLawFamily P D m (ι := ι))
  let S := {x : (b : Option ι) → starBlockCoordinates P D b | |c.eval x-w| ≤ s}
  change μ.real S ≤ C*s^(1/24:ℝ)
  have hsPow : s ≤ s^(1/24:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num : (1/24:ℝ) ≤ 1)
  by_cases hsq : s < 1/4
  · let δ := s^(5/16:ℝ)
    have hδ : 0 < δ := Real.rpow_pos_of_pos hs _
    have hsδ : s ≤ δ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num : (5/16:ℝ) ≤ 1)
    have hsmallHalf : c.crossEnergy ≤ 1/2 := by
      have hpow : s^(2/3:ℝ) ≤ Real.sqrt s := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num)
      have hroot : Real.sqrt s ≤ 1/2 := by nlinarith [Real.sq_sqrt hs.le,Real.sqrt_nonneg s]
      exact hSmall.trans (hpow.trans hroot)
    have hEnergy' : c.localEnergy+c.crossEnergy = 1 := hEnergy
    have hEl : 1/2 ≤ c.localEnergy := by linarith
    have hElp : 0 < c.localEnergy := by linarith
    let B := Real.sqrt c.localEnergy
    have hB : 0 < B := Real.sqrt_pos.mpr hElp
    have hBhalf : 1/2 ≤ B := by nlinarith [Real.sq_sqrt hElp.le,Real.sqrt_nonneg c.localEnergy]
    let T := {x : (b : Option ι) → starBlockCoordinates P D b | |c.localEval x-w| ≤ 2*δ}
    let R := {x : (b : Option ι) → starBlockCoordinates P D b | δ < |c.crossEval x|}
    have hUnion : S ⊆ T ∪ R := by
      intro x hx
      change |c.eval x-w| ≤ s at hx
      by_cases hr : δ < |c.crossEval x|
      · exact Or.inr hr
      · apply Or.inl
        change |c.localEval x-w| ≤ 2*δ
        have ht : c.localEval x-w = (c.eval x-w)-c.crossEval x := by unfold RealStarCoefficients.eval; ring
        rw [ht]
        exact (abs_sub _ _).trans (by linarith [le_of_not_gt hr])
    have hLocalProb : μ.real T ≤ A0*4^(1/7:ℝ)*s^(1/24:ℝ) := by
      have hsb := (hLocal c m hElp (w/B:ℝ)).mono_constant (le_max_left A 1)
      have hAll := hsb.all_positive hA01 (by norm_num) (4*δ) (by positivity)
      have hsub : T ⊆ {x | ‖(c.localEval x:ℂ)/(B:ℂ)-(w/B:ℝ)‖ ≤ 4*δ} := by
        intro x hx
        change |c.localEval x-w| ≤ 2*δ at hx
        change ‖(c.localEval x:ℂ)/(B:ℂ)-(w/B:ℝ)‖ ≤ 4*δ
        simp only [← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        rw [← sub_div,abs_div,abs_of_pos hB,div_le_iff₀ hB]
        nlinarith
      have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hAll)
      have hreal : μ.real T ≤ A0*(4*δ)^(1/7:ℝ) := by
        change μ.real T ≤ (ENNReal.ofReal (A0*(4*δ)^(1/7:ℝ))).toReal at hp
        rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ A0*(4*δ)^(1/7:ℝ))] at hp
      have he : (4*δ)^(1/7:ℝ) = 4^(1/7:ℝ)*s^(5/112:ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hδ.le]
        dsimp [δ]
        rw [← Real.rpow_mul hs.le]
        norm_num
      rw [he] at hreal
      have hpow : s^(5/112:ℝ) ≤ s^(1/24:ℝ) := Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ A0*4^(1/7:ℝ))]
    have hTail : μ.real R ≤ V*s^(1/24:ℝ) := by
      obtain ⟨hi,hbound⟩ := hCross c m
      have hh := function_abs_tail_square_bound μ c.crossEval hi hδ
      have hpow : s^(2/3:ℝ)/δ^2 = s^(1/24:ℝ) := by
        dsimp [δ]
        rw [← Real.rpow_natCast,← Real.rpow_mul hs.le,← Real.rpow_sub hs]
        norm_num
      calc
        _ ≤ (∫ x, c.crossEval x^2 ∂μ)/δ^2 := hh
        _ ≤ V*c.crossEnergy/δ^2 := div_le_div_of_nonneg_right hbound (sq_nonneg δ)
        _ ≤ V*s^(2/3:ℝ)/δ^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall hV.le) (sq_nonneg δ)
        _ = V*s^(1/24:ℝ) := by rw [mul_div_assoc,hpow]
    have hh := (measureReal_mono (μ := μ) hUnion).trans (measureReal_union_le T R)
    have hCoeff : A0*4^(1/7:ℝ)+V ≤ C := by dsimp [C]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg hs.le (1/24:ℝ))]
  · have hprob : μ.real S ≤ 1 := by
      calc
        _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ S)
        _ = 1 := probReal_univ
    exact hprob.trans ((by linarith : (1:ℝ) ≤ 4*s).trans
      ((mul_le_mul_of_nonneg_left hsPow (by norm_num : (0:ℝ) ≤ 4)).trans
        (mul_le_mul_of_nonneg_right h4C (Real.rpow_nonneg hs.le _))))

end EllipticLaw
