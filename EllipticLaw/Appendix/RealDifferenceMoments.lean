module

public import EllipticLaw.Appendix.CharacteristicShellGap
public import EllipticLaw.Appendix.SmallBallIndependentDifference
public import EllipticLaw.Appendix.DensitySublevelBounds

/-! # Second moments and shell probabilities for an independent difference -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem HasPowerSmallBall.measureReal_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℂ} {C a t : ℝ}
    (h : HasPowerSmallBall μ f C a) (hC : 0 ≤ C) (ht : 0 < t) (ht1 : t < 1) :
    μ.real {x | ‖f x‖ ≤ t} ≤ C*t^a := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h t ht ht1)
  simpa only [← measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ C*t^a)] using hh

theorem realDifference_secondMoment_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x^2) μ) :
    Integrable (fun x : ℝ => x^2) (realDifferenceLaw μ) ∧
      (∫ x : ℝ, x^2 ∂(realDifferenceLaw μ)) ≤ 4 * ∫ x : ℝ, x^2 ∂μ := by
  have hm : Integrable (fun p : ℝ × ℝ => 2*p.1^2+2*p.2^2) (μ.prod μ) :=
    ((hμ.comp_fst μ).const_mul 2).add ((hμ.comp_snd μ).const_mul 2)
  have hle : ∀ p : ℝ × ℝ, (p.1-p.2)^2 ≤ 2*p.1^2+2*p.2^2 := by
    intro p
    nlinarith [sq_nonneg (p.1+p.2)]
  have hi : Integrable (fun p : ℝ × ℝ => (p.1-p.2)^2) (μ.prod μ) := by
    apply hm.mono' (by fun_prop)
    filter_upwards [] with p
    change ‖(p.1-p.2)^2‖ ≤ 2*p.1^2+2*p.2^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle p
  have hmap : Integrable (fun x : ℝ => x^2) (realDifferenceLaw μ) := by
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hi
  refine ⟨hmap, ?_⟩
  rw [realDifferenceLaw, integral_map (by fun_prop) (by fun_prop)]
  calc
    _ ≤ ∫ p : ℝ × ℝ, 2*p.1^2+2*p.2^2 ∂(μ.prod μ) := integral_mono hi hm hle
    _ = _ := by
      rw [integral_add ((hμ.comp_fst μ).const_mul 2) ((hμ.comp_snd μ).const_mul 2),
        integral_const_mul, integral_const_mul, integral_prod _ (hμ.comp_fst μ),
        integral_prod _ (hμ.comp_snd μ)]
      simp
      ring

theorem realDifference_smallBall (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C a : ℝ} (hC : 0 ≤ C)
    (hSB : ∀ w : ℂ, HasPowerSmallBall μ (fun x => (x : ℂ)-w) C a)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (realDifferenceLaw μ).real {x | |x| ≤ δ} ≤ C*δ^a := by
  have hp := independent_perturbation_smallBall μ μ
    (show Measurable (fun x : ℝ => (x : ℂ)) by fun_prop)
    (show Measurable (fun x : ℝ => (x : ℂ)) by fun_prop) hSB 0
  have hh := hp.measureReal_bound hC hδ hδ1
  rw [realDifferenceLaw, map_measureReal_apply (by fun_prop) (by measurability)]
  have he : (fun p : ℝ × ℝ => |p.1-p.2| ≤ δ) =
      (fun p : ℝ × ℝ => ‖(p.2 : ℂ)-(p.1 : ℂ)-0‖ ≤ δ) := by
    funext p
    simp only [sub_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
  simpa only [Set.preimage_ofPred_eq, he] using hh

theorem shell_probability_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ R p q : ℝ}
    (hsmall : μ.real {x | |x| ≤ δ} ≤ p) (htail : μ.real {x | R < |x|} ≤ q) :
    1-p-q ≤ μ.real {x | δ ≤ |x| ∧ |x| ≤ R} := by
  let E : Set ℝ := {x | δ ≤ |x| ∧ |x| ≤ R}
  have hE : MeasurableSet E := by dsimp [E]; measurability
  have hsub : Eᶜ ⊆ {x | |x| ≤ δ} ∪ {x | R < |x|} := by
    intro x hx
    by_cases hδ : |x| ≤ δ
    · exact Or.inl hδ
    · exact Or.inr (lt_of_not_ge (fun hR => hx ⟨(lt_of_not_ge hδ).le,hR⟩))
  have hh := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [measureReal_compl hE, probReal_univ] at hh
  change 1-p-q ≤ μ.real E
  linarith

theorem exists_small_power_radius {C a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C*δ^a < 1/4 := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+2)) atTop (nhds 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using h
  have hp := (ht.rpow_const_nhds_zero ha).const_mul C
  have hh : ∀ᶠ n : ℕ in atTop, C*((1:ℝ)/((n:ℝ)+2))^a < 1/4 :=
    hp.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨n,hn⟩ := hh.exists
  refine ⟨1/((n:ℝ)+2),by positivity,?_,hn⟩
  apply (div_lt_one (by positivity)).mpr
  linarith [Nat.cast_nonneg n (α := ℝ)]

end EllipticLaw
