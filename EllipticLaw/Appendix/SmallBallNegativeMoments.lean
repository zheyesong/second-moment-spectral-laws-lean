module

public import EllipticLaw.Appendix.IntegrableTailBound
public import EllipticLaw.Appendix.PowerSmallBall

/-! # Appendix A.3: negative moments from power small-ball estimates -/

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def negativeMomentExcess (b : ℝ) (z : ℂ) : ℝ := max 0 (‖z‖ ^ (-b) - 1)

theorem negativeMomentExcess_measurable (b : ℝ) : Measurable (negativeMomentExcess b) := by
  unfold negativeMomentExcess
  fun_prop

theorem negativeMomentExcess_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} {C a b : ℝ} (h : HasPowerSmallBall μ f C a)
    (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    μ {x | t < negativeMomentExcess b (f x)} ≤
      ENNReal.ofReal (C * (t + 1) ^ (-a / b)) := by
  let u := (t + 1) ^ (-1 / b)
  have ht1 : 1 < t + 1 := by linarith
  have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hu1 : u < 1 := by
    dsimp [u]
    exact Real.rpow_lt_one_of_one_lt_of_neg ht1 (div_neg_of_neg_of_pos (by norm_num) hb)
  have hub : u ^ (-b) = t + 1 := by
    dsimp [u]
    rw [← Real.rpow_mul (by linarith : 0 ≤ t + 1)]
    have he : (-1 / b) * (-b) = 1 := by field_simp
    rw [he, Real.rpow_one]
  have hsub : {x | t < negativeMomentExcess b (f x)} ⊆ {x | ‖f x‖ ≤ u} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, negativeMomentExcess, lt_max_iff] at hx
    have hp : t + 1 < ‖f x‖ ^ (-b) := by rcases hx with hx | hx <;> linarith
    have hn : 0 < ‖f x‖ := by
      by_contra hh
      have hz : ‖f x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      rw [hz, Real.zero_rpow (neg_ne_zero.mpr hb.ne')] at hp
      linarith
    have hh : ‖f x‖ < u :=
      (Real.rpow_lt_rpow_iff_of_neg hu hn (neg_neg_of_pos hb)).mp (by rw [hub]; exact hp)
    exact hh.le
  have hua : u ^ a = (t + 1) ^ (-a / b) := by
    dsimp [u]
    rw [← Real.rpow_mul (by linarith : 0 ≤ t + 1)]
    congr 1
    ring
  calc
    _ ≤ μ {x | ‖f x‖ ≤ u} := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * u ^ a) := h u hu hu1
    _ = _ := by rw [hua]

theorem HasPowerSmallBall.negativeMoment_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} {C a b : ℝ}
    (h : HasPowerSmallBall μ f C a) (hf : Measurable f) (hC : 0 ≤ C)
    (hb : 0 < b) (hba : b < a) :
    Integrable (fun x => ‖f x‖ ^ (-b)) μ ∧
      (∫ x, ‖f x‖ ^ (-b) ∂μ) ≤ 1 + C * ∫ t : ℝ in Set.Ioi 0, (t + 1) ^ (-a / b) := by
  have hp : -a / b < -1 := (div_lt_iff₀ hb).mpr (by linarith)
  have htail : IntegrableOn (fun t : ℝ => C * (t + 1) ^ (-a / b)) (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt hp (by norm_num : -(1 : ℝ) < 0)).const_mul C
  obtain ⟨hg, hgb⟩ := integrable_tail_integrable_bound μ
    ((negativeMomentExcess_measurable b).comp hf) (fun x => le_max_left _ _)
    htail (fun t ht => mul_nonneg hC (Real.rpow_nonneg (by linarith) _))
    (fun t ht => negativeMomentExcess_tail h hb ht)
  have hmeas : Measurable (fun x => ‖f x‖ ^ (-b)) := by fun_prop
  have hle : ∀ x, ‖f x‖ ^ (-b) ≤ negativeMomentExcess b (f x) + 1 := by
    intro x
    have hh := le_max_right 0 (‖f x‖ ^ (-b) - 1)
    dsimp only [negativeMomentExcess]
    linarith
  have hi : Integrable (fun x => ‖f x‖ ^ (-b)) μ :=
    (hg.add (integrable_const 1)).mono_nonneg hmeas.aestronglyMeasurable
      (ae_of_all μ (fun x => Real.rpow_nonneg (norm_nonneg _) _)) (ae_of_all μ hle)
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi (hg.add (integrable_const 1)) hle
  rw [integral_add' hg (integrable_const 1)] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  rw [integral_const_mul] at hgb
  linarith

end EllipticLaw
