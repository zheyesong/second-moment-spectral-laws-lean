module

public import EllipticLaw.Appendix.StarRealProjection
public import EllipticLaw.Appendix.RealStarSmallBall
public import EllipticLaw.Appendix.StarLawFamily
public import EllipticLaw.Appendix.StarSmallBallScale

/-! # The shift-uniform complex star bound, common to the original and all approximations -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem exists_star_energy_projection (P : PairLaw) (D : DiagonalLaw)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ starPaperBSq P D c ≤ 2*(starRealProjection P D c α).energy := by
  have hSplit := starRealProjection_energy_split P D c
  by_cases h : starPaperBSq P D c ≤ 2*(starRealProjection P D c 1).energy
  · exact ⟨1,norm_one,h⟩
  · refine ⟨-Complex.I,by simp,?_⟩
    linarith

theorem star_shift_smallBall_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (m : Option ℕ), 0 < starPaperB P D c → ∀ w : ℂ,
      HasPowerSmallBall (starLawFamily P D m ι)
        (fun ω => (starPolynomialEval P D c ω-w)/(starPaperB P D c:ℂ)) A (1/24) := by
  obtain ⟨C,hC,hReal⟩ := realStar_normalized_smallBall P D
  let A := max (C*2^(1/24:ℝ)) 1
  refine ⟨A,le_max_right _ _,?_⟩
  intro ι _ _ c m hB w s hs hs1
  classical
  obtain ⟨α,hα,hRetain⟩ := exists_star_energy_projection P D c
  let q := starRealProjection P D c α
  let B := starPaperB P D c
  let b := Real.sqrt q.energy
  have hB2 : B^2 = starPaperBSq P D c := starPaperB_sq P D c
  have hE : 0 < q.energy := by nlinarith [sq_pos_of_pos hB]
  have hb : 0 < b := Real.sqrt_pos.mpr hE
  have hb2 : b^2 = q.energy := Real.sq_sqrt hE.le
  have hBb : B ≤ 2*b := by nlinarith
  let w0 := (α*(w-c .constant)).re/b
  have hsb := hReal q m hE (w0:ℂ)
  have hp := hsb.all_positive hC (by norm_num : (0:ℝ) ≤ 1/24) (2*s) (by positivity)
  let e := starBlockSampleEquiv P D ι
  let S := {ω : StarCoordinates P D ι | ‖(starPolynomialEval P D c ω-w)/(B:ℂ)‖ ≤ s}
  have hsub : e ⁻¹' S ⊆ {x | ‖(q.eval x:ℂ)/(b:ℂ)-(w0:ℂ)‖ ≤ 2*s} := by
    intro x hx
    change ‖(starPolynomialEval P D c (e x)-w)/(B:ℂ)‖ ≤ s at hx
    have hx' := (norm_div_real_le_iff hB _ s).mp hx
    have hRe : q.eval x-(α*(w-c .constant)).re =
        (α*(starPolynomialEval P D c (e x)-w)).re := by
      rw [starRealProjection_eval]
      simp only [mul_sub,Complex.sub_re]
      ring
    change ‖(q.eval x:ℂ)/(b:ℂ)-(w0:ℂ)‖ ≤ 2*s
    simp only [← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp only [w0]
    rw [← sub_div,hRe,abs_div,abs_of_pos hb,div_le_iff₀ hb]
    have hNorm : |(α*(starPolynomialEval P D c (e x)-w)).re| ≤ ‖starPolynomialEval P D c (e x)-w‖ := by
      simpa only [norm_mul,hα,one_mul] using Complex.abs_re_le_norm (α*(starPolynomialEval P D c (e x)-w))
    nlinarith
  have hMP := starLawFamily_blockSample_measurePreserving P D m ι
  change (starLawFamily P D m ι) S ≤ ENNReal.ofReal (A*s^(1/24:ℝ))
  rw [← hMP.measure_preimage_equiv S]
  calc
    _ ≤ (Measure.pi (realStarBlockLawFamily P D m)) {x | ‖(q.eval x:ℂ)/(b:ℂ)-(w0:ℂ)‖ ≤ 2*s} := measure_mono hsub
    _ ≤ ENNReal.ofReal (C*(2*s)^(1/24:ℝ)) := hp
    _ ≤ ENNReal.ofReal (A*s^(1/24:ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le]
      calc
        _ = (C*2^(1/24:ℝ))*s^(1/24:ℝ) := by ring
        _ ≤ A*s^(1/24:ℝ) := mul_le_mul_of_nonneg_right (le_max_left (C*2^(1/24:ℝ)) 1)
          (Real.rpow_nonneg hs.le (1/24:ℝ))

end EllipticLaw
