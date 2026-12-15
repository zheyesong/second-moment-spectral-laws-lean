module

public import EllipticLaw.Appendix.StarSmallBallTheorem
public import EllipticLaw.Appendix.SmallBallSecondMomentLower

/-! # Two-sided paper-scale second moments with constants common to all approximations -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem star_secondMoment_upper_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (m : Option ℕ),
      Integrable (fun ω => ‖starPolynomialEval P D c ω‖^2) (starLawFamily P D m ι) ∧
      (∫ ω, ‖starPolynomialEval P D c ω‖^2 ∂(starLawFamily P D m ι)) ≤ V*starPaperMSq P D c := by
  obtain ⟨V,hV,hVar⟩ := star_variance_upper_uniform P D
  let K := 2*max V 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro ι _ _ c m
  let μ := starLawFamily P D m ι
  let f := starPolynomialEval P D c
  have hm : Measurable f := (starPolynomialEval_continuous P D c).measurable
  obtain ⟨hi,hv⟩ := hVar c m
  have hCenteredMem : MemLp (fun ω => f ω-c .constant) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hm.sub_const _).aestronglyMeasurable).mpr hi
  have hMem : MemLp f 2 μ := by
    have he : (fun ω => f ω-c .constant)+(fun _ => c .constant) = f := by funext ω; simp
    have hh := hCenteredMem.add (memLp_const (c .constant))
    rw [he] at hh
    exact hh
  have hiFull := memLp_norm_square_integrable hMem
  refine ⟨hiFull,?_⟩
  have hPt (ω) : ‖f ω‖^2 ≤ 2*‖f ω-c .constant‖^2+2*‖c .constant‖^2 := by
    have hn := norm_add_le (f ω-c .constant) (c .constant)
    rw [sub_add_cancel] at hn
    nlinarith [sq_nonneg (‖f ω-c .constant‖-‖c .constant‖),norm_nonneg (f ω)]
  have hVB : V*starPaperBSq P D c ≤ max V 1*starPaperBSq P D c :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (starPaperBSq_nonneg P D c)
  have hConst : ‖c .constant‖^2 ≤ max V 1*‖c .constant‖^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right V 1) (sq_nonneg ‖c .constant‖)]
  calc
    _ ≤ ∫ ω, 2*‖f ω-c .constant‖^2+2*‖c .constant‖^2 ∂μ :=
      integral_mono hiFull ((hi.const_mul 2).add (integrable_const _)) hPt
    _ = 2*(∫ ω, ‖f ω-c .constant‖^2 ∂μ)+2*‖c .constant‖^2 := by
      rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,integral_const]
      simp
      rfl
    _ ≤ K*starPaperMSq P D c := by
      rw [starPaperMSq_eq_constant_add_BSq]
      dsimp [K]
      nlinarith

theorem star_secondMoment_twoSided_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (m : Option ℕ),
      starPaperMSq P D c ≤ K*(∫ ω, ‖starPolynomialEval P D c ω‖^2 ∂(starLawFamily P D m ι)) ∧
      (∫ ω, ‖starPolynomialEval P D c ω‖^2 ∂(starLawFamily P D m ι)) ≤ K*starPaperMSq P D c := by
  obtain ⟨A,hA,hFull⟩ := star_full_smallBall_uniform P D
  obtain ⟨U,hU,hUpper⟩ := star_secondMoment_upper_uniform P D
  obtain ⟨L,hL,hLower⟩ := powerSmallBall_secondMoment_lower_constant hA (by norm_num : (0:ℝ) < 1/48)
  refine ⟨max L U,hL.trans_le (le_max_left _ _),?_⟩
  intro ι _ _ c m
  obtain ⟨hi,hup⟩ := hUpper c m
  refine ⟨?_,hup.trans (mul_le_mul_of_nonneg_right (le_max_right L U) (starPaperMSq_nonneg P D c))⟩
  by_cases hc : c = 0
  · subst c
    simp [starPaperMSq,starPolynomialEval]
  · have hh := hLower (starLawFamily P D m ι) (starPolynomialEval P D c) (starPaperM_pos P D c hc) hi (hFull c hc m)
    rw [starPaperM_sq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left L U) (integral_nonneg (fun _ => sq_nonneg _)))

theorem star_variance_twoSided_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : StarFeatureIndex ι P.dim D.dim → ℂ) (m : Option ℕ),
      starPaperBSq P D c ≤ K*(∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(starLawFamily P D m ι)) ∧
      (∫ ω, ‖starPolynomialEval P D c ω-c .constant‖^2 ∂(starLawFamily P D m ι)) ≤ K*starPaperBSq P D c := by
  obtain ⟨A,hA,hShift⟩ := star_shift_smallBall_uniform P D
  obtain ⟨U,hU,hUpper⟩ := star_variance_upper_uniform P D
  obtain ⟨L,hL,hLower⟩ := powerSmallBall_secondMoment_lower_constant hA (by norm_num : (0:ℝ) < 1/24)
  refine ⟨max L U,hL.trans_le (le_max_left _ _),?_⟩
  intro ι _ _ c m
  obtain ⟨hi,hup⟩ := hUpper c m
  refine ⟨?_,hup.trans (mul_le_mul_of_nonneg_right (le_max_right L U) (starPaperBSq_nonneg P D c))⟩
  by_cases hB : 0 < starPaperB P D c
  · have hh := hLower (starLawFamily P D m ι) (fun ω => starPolynomialEval P D c ω-c .constant)
      hB hi (hShift c m hB (c .constant))
    rw [starPaperB_sq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left L U) (integral_nonneg (fun _ => sq_nonneg _)))
  · have hZero : starPaperBSq P D c = 0 := by
      have hBp : 0 ≤ starPaperB P D c := Real.sqrt_nonneg _
      have hz : starPaperB P D c = 0 := by linarith
      rw [← starPaperB_sq,hz]
      simp
    rw [hZero]
    positivity

end EllipticLaw
