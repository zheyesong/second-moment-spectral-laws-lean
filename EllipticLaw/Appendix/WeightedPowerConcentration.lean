module

public import EllipticLaw.Appendix.WeightedCharacteristicBounds
public import EllipticLaw.Appendix.IndependentRealConcentration
public import EllipticLaw.Appendix.RealDifferenceMoments

/-! # Optimal power from the compact Fourier and single-block split -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem weighted_power_concentration_from_characteristics {C c T α : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hT : 0 < T) (hα : 0 < α) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
      (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (w : ι → ℝ),
      (∑ i, (w i)^2 = 1) →
      (∀ i a, HasPowerSmallBall μ (fun ω => (X i ω : ℂ)-a) C α) →
      (∀ i t, |t| ≤ T → ‖charFun (μ.map (X i)) t‖ ≤ Real.exp (-c*t^2)) →
      ∀ a s : ℝ, 0 < s → s < 1 →
        μ.real {ω | |(∑ i, w i*X i ω)-a| ≤ s} ≤ A*s^(α/(1+α)) := by
  classical
  let K := max 1 (2/T)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hKT : 2 ≤ K*T := (div_le_iff₀ hT).mp (le_max_right _ _)
  let L := Real.sqrt (Real.pi/c)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hprod : 0 ≤ 2*K*L := by positivity
  have hCp : C ≤ C+2*K*L+1 := by linarith
  have hLp : 2*K*L ≤ C+2*K*L+1 := by linarith
  refine ⟨C+2*K*L+1,by positivity,?_⟩
  intro ι Ω _ _ μ _ X hX hi w hw hSB hgap a s hs hs1
  let β := α/(1+α)
  have hden : 0 < 1+α := by linarith
  have hβ : 0 < β := div_pos hα hden
  have hβ1 : β < 1 := (div_lt_one hden).mpr (by linarith)
  let b := s^β
  have hb : 0 < b := Real.rpow_pos_of_pos hs _
  have hsb : s ≤ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1.le hβ1.le
  have hbp : b ≤ s^β := le_rfl
  have hquotPower : (s/b)^α = s^β := by
    rw [Real.div_rpow hs.le hb.le]
    change s^α/(s^β)^α = s^β
    rw [← Real.rpow_mul hs.le,← Real.rpow_sub hs]
    congr 1
    dsimp only [β]
    field_simp
    ring
  have hF : Measurable (fun ω => ∑ i, w i*X i ω) := by fun_prop
  by_cases hmax : ∀ i, |w i| ≤ b
  · let r := 1/(K*b)
    have hr : 0 < r := by dsimp [r]; positivity
    let ν := μ.map (fun ω => ∑ i, w i*X i ω)
    haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
    have hchar : ∀ t : ℝ, |t| ≤ 2*r → ‖charFun ν t‖ ≤ Real.exp (-c*t^2) := by
      intro t ht
      apply independent_weighted_gaussian_char_bound μ X hX hi w hw hgap hmax
      have htb := mul_le_mul_of_nonneg_right ht hb.le
      have he : (2*r)*b = 2/K := by dsimp [r]; field_simp
      rw [he] at htb
      exact htb.trans ((div_le_iff₀ hK).mpr (by nlinarith))
    have hbound := shifted_concentration_of_local_gaussian_char_bound ν hr hc hchar a
    have hrinv : r⁻¹ = K*b := by dsimp [r]; simp
    rw [hrinv] at hbound
    have hevent : μ.real {ω | |(∑ i, w i*X i ω)-a| ≤ s} ≤
        ν.real {x | |x-a| ≤ K*b} := by
      rw [show ν = μ.map (fun ω => ∑ i, w i*X i ω) from rfl,
        map_measureReal_apply hF (by measurability)]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change |(∑ i, w i*X i ω)-a| ≤ s at hω
      change |(∑ i, w i*X i ω)-a| ≤ K*b
      exact hω.trans (hsb.trans (by simpa using mul_le_mul_of_nonneg_right hK1 hb.le))
    have he : 2/r*Real.sqrt (Real.pi/c) = 2*K*L*b := by
      dsimp [r,L]
      field_simp
    rw [he] at hbound
    have hh : 2*K*L*b ≤ 2*K*L*s^β := mul_le_mul_of_nonneg_left hbp (by positivity)
    exact (hevent.trans hbound).trans (hh.trans (mul_le_mul_of_nonneg_right hLp (Real.rpow_nonneg hs.le _)))
  · push Not at hmax
    obtain ⟨i,hiw⟩ := hmax
    have hwi : w i ≠ 0 := abs_pos.mp (hb.trans hiw)
    have hquot : 0 < s/|w i| := div_pos hs (abs_pos.mpr hwi)
    have hquotb : s/|w i| < s/b := div_lt_div_of_pos_left hs hb hiw
    have hquot1 : s/|w i| < 1 := (div_lt_one (abs_pos.mpr hwi)).mpr (hsb.trans_lt hiw)
    have hwInd : iIndepFun (fun j ω => w j*X j ω) μ :=
      hi.comp (fun j x => w j*x) (fun _ => by fun_prop)
    let Y : Ω → ℝ := fun ω => ∑ j ∈ Finset.univ.erase i, w j*X j ω
    have hY : Measurable Y := by dsimp [Y]; fun_prop
    have hind : IndepFun (fun ω => w i*X i ω) Y μ := by
      have h := (hwInd.indepFun_finsetSum_of_notMem (fun j => by fun_prop)
        (by simp : i ∉ Finset.univ.erase i)).symm
      have he : (∑ j ∈ Finset.univ.erase i, fun ω => w j*X j ω) = Y := by
        funext ω
        simp only [Finset.sum_apply,Y]
      rw [he] at h
      exact h
    have hh := independent_real_add_concentration μ (by fun_prop) hY hind
      (fun a => weighted_real_single_concentration μ hC hwi hs hquot1 (hSB i) a) a
    have hsum : ∀ ω, w i*X i ω+Y ω = ∑ j, w j*X j ω := by
      intro ω
      dsimp [Y]
      rw [add_comm]
      exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
    simp_rw [hsum] at hh
    have hp : μ.real {ω | |(∑ j, w j*X j ω)-a| ≤ s} ≤ C*(s/|w i|)^α := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
      simpa only [← measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(s/|w i|)^α)] using h
    have hqpow : (s/|w i|)^α ≤ s^β := by
      rw [← hquotPower]
      exact Real.rpow_le_rpow hquot.le hquotb.le hα.le
    have hh2 := mul_le_mul_of_nonneg_left hqpow hC
    exact hp.trans (hh2.trans (mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hs.le _)))

end EllipticLaw
