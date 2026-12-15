module

public import EllipticLaw.Appendix.PaleyZygmund

/-! # A quantitative Jensen-gap bound from Bernstein concentration and two exponential moments -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem log_mgf_mean_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hiY : Integrable Y μ) (t : ℝ) (hi : Integrable (fun x => Real.exp (t * Y x)) μ) :
    t * (∫ x, Y x ∂μ) ≤ Real.log (mgf Y μ t) := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ (fun x => Set.mem_univ (t * Y x))) (hiY.const_mul t) hi
  rw [integral_const_mul] at hj
  have hh := Real.log_le_log (Real.exp_pos _) hj
  rwa [Real.log_exp] at hh

theorem log_mgf_four_sub_twice_log_mgf_two_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hi2 : Integrable (fun x => Real.exp (2 * Y x)) μ)
    (hi4 : Integrable (fun x => Real.exp (4 * Y x)) μ) :
    0 ≤ Real.log (mgf Y μ 4) - 2 * Real.log (mgf Y μ 2) := by
  have he (x : Ω) : Real.exp (2 * Y x) ^ 2 = Real.exp (4 * Y x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hiX : Integrable (fun x => Real.exp (2 * Y x) ^ 2) μ := by simpa only [he] using! hi4
  have hMF : mgf Y μ 2 ^ 2 ≤ mgf Y μ 4 := by
    simpa only [he, mgf] using! integral_sq_le_integral_square hi2 hiX
  have hh := Real.log_le_log (sq_pos_of_pos (mgf_pos hi2)) hMF
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith

theorem bernstein_jensen_gap_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hiY : Integrable Y μ)
    (hi2 : Integrable (fun x => Real.exp (2 * Y x)) μ)
    (hi4 : Integrable (fun x => Real.exp (4 * Y x)) μ)
    {c N : ℝ} (hc : 0 < c) (hN : 0 < N)
    (htail : ∀ s : ℝ, 0 ≤ s → μ.real {x | s ≤ Y x - ∫ y, Y y ∂μ} ≤
      2 * Real.exp (-c * min (s ^ 2 / N) s)) :
    let R := Real.log (mgf Y μ 4) - 2 * Real.log (mgf Y μ 2) + Real.log 8
    0 ≤ Real.log (mgf Y μ 2) / 2 - (∫ x, Y x ∂μ) ∧
      Real.log (mgf Y μ 2) / 2 - (∫ x, Y x ∂μ) ≤
        Real.log 2 / 2 + Real.sqrt (N * (R / c)) + R / c := by
  let M := mgf Y μ 2
  let F := mgf Y μ 4
  let m := ∫ x, Y x ∂μ
  let R := Real.log F - 2 * Real.log M + Real.log 8
  let gap := Real.log M / 2 - m
  have hM : 0 < M := mgf_pos hi2
  have hF : 0 < F := mgf_pos hi4
  have he (x : Ω) : Real.exp (2 * Y x) ^ 2 = Real.exp (4 * Y x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hX2 : Integrable (fun x => Real.exp (2 * Y x) ^ 2) μ := by
    simpa only [he] using! hi4
  have hMF : M ^ 2 ≤ F := by
    simpa only [he, mgf] using! integral_sq_le_integral_square hi2 hX2
  have hratio : 0 ≤ Real.log F - 2 * Real.log M := by
    have hh := Real.log_le_log (sq_pos_of_pos hM) hMF
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have hR : 0 ≤ R := by
    have h8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp only [R]
    linarith
  have hRc : 0 ≤ R / c := div_nonneg hR hc.le
  have hroot : 0 ≤ Real.sqrt (N * (R / c)) := Real.sqrt_nonneg _
  have hgap : 0 ≤ gap := by
    have hh := log_mgf_mean_lower μ hiY 2 hi2
    change 2 * m ≤ Real.log M at hh
    dsimp only [gap]
    linarith
  refine ⟨hgap, ?_⟩
  change gap ≤ Real.log 2 / 2 + Real.sqrt (N * (R / c)) + R / c
  by_cases hsmall : gap ≤ Real.log 2 / 2
  · linarith
  let s := gap - Real.log 2 / 2
  have hs : 0 < s := sub_pos.mpr (lt_of_not_ge hsmall)
  let A : Set Ω := {x | M / 2 ≤ Real.exp (2 * Y x)}
  have hPZ : M ^ 2 ≤ 4 * F * μ.real A := by
    have hXm : Measurable (fun x => Real.exp (2 * Y x)) := (measurable_const.mul hY).exp
    have hh := paley_zygmund_half μ hXm
      (fun x => Real.exp_nonneg _) hi2 hX2 hM
    simpa only [he, mgf] using! hh
  have hsub : A ⊆ {x | s ≤ Y x - m} := by
    intro x hx
    have hp : M / 2 ≤ Real.exp (2 * Y x) := hx
    have hh := Real.log_le_log (div_pos hM (by norm_num)) hp
    rw [Real.log_div hM.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hh
    change s ≤ Y x - m
    dsimp only [s, gap]
    linarith
  have hprob : μ.real A ≤ 2 * Real.exp (-c * min (s ^ 2 / N) s) :=
    (measureReal_mono hsub).trans (htail s hs.le)
  have hcompare : M ^ 2 ≤ (8 * F) * Real.exp (-c * min (s ^ 2 / N) s) := by
    have hh := mul_le_mul_of_nonneg_left hprob (show 0 ≤ 4 * F by positivity)
    nlinarith
  have hrate : c * min (s ^ 2 / N) s ≤ R := by
    have hh := Real.log_le_log (sq_pos_of_pos hM) hcompare
    rw [Real.log_pow, Real.log_mul (mul_ne_zero (by norm_num) hF.ne') (Real.exp_ne_zero _),
      Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hF.ne', Real.log_exp] at hh
    dsimp only [R]
    linarith
  have hmin : min (s ^ 2 / N) s ≤ R / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hrate)
  have hbound : s ≤ Real.sqrt (N * (R / c)) + R / c := by
    rcases min_le_iff.mp hmin with hquad | hlin
    · have hsq : s ^ 2 ≤ N * (R / c) := by
        simpa only [mul_comm] using! (div_le_iff₀ hN).mp hquad
      have hh := (Real.le_sqrt hs.le (mul_nonneg hN.le hRc)).mpr hsq
      linarith
    · linarith
  dsimp only [s] at hbound
  linarith

end EllipticLaw
