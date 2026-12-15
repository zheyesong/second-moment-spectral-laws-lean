module

public import EllipticLaw.Section3
public import EllipticLaw.Appendix.EllipticDysonInfinity

/-! # Recovering potential convergence from height-trace convergence

Uniform normalization at infinity and dominated integration on each fixed
positive-height interval turn pointwise derivative limits into potential limits.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem height_trace_integral_tendsto (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hcont : ∀ n, ContinuousOn (f n) (Set.Ioi (0:ℝ)))
    (hbound : ∀ n t, 0 < t → 0 ≤ f n t ∧ f n t ≤ 1/t)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n => f n t) atTop (nhds (g t)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n => ∫ t in a..b, f n t) atTop (nhds (∫ t in a..b, g t)) := by
  have hc (n : ℕ) : ContinuousOn (f n) (Set.Icc a b) :=
    (hcont n).mono (fun _ ht => ha.trans_le ht.1)
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Icc a b)) (fun _ : ℝ => 1/a)
    (Filter.Eventually.of_forall (fun n => (hc n).integrableOn_Icc.aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht0 := ha.trans_le ht.1
      rw [Real.norm_eq_abs,abs_of_nonneg (hbound n t ht0).1]
      exact (hbound n t ht0).2.trans (one_div_le_one_div_of_le ha ht.1)))
    (integrable_const (1/a)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hlim t (ha.trans_le ht.1))
  simpa only [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc] using hh

theorem height_potential_convergence_of_trace_limit
    (F f : ℕ → ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ)
    (hder : ∀ n t, 0 < t → HasDerivAt (F n) (f n t) t)
    (hcont : ∀ n, ContinuousOn (f n) (Set.Ioi (0:ℝ)))
    (hbound : ∀ n t, 0 < t → 0 ≤ f n t ∧ f n t ≤ 1/t)
    (C : ℝ) (hnorm : ∀ n t, 0 < t → 0 ≤ F n t-Real.log t ∧ F n t-Real.log t ≤ C/t^2)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n => f n t) atTop (nhds (ellipticDysonV ρ z t)))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => F n η) atTop (nhds (ellipticDysonPotential ρ z η)) := by
  let T : ℕ → ℝ := fun m => η+(m+1:ℝ)
  have hT (m : ℕ) : η ≤ T m := by dsimp [T]; linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hTpos (m : ℕ) : 0 < T m := hη.trans_le (hT m)
  have hFtc (n m : ℕ) : (∫ t in η..T m, f n t) = F n (T m)-F n η := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le (hT m)] at ht
      exact hder n t (hη.trans_le ht.1)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (hT m)]
      exact (hcont n).mono (fun _ ht => hη.trans_le ht.1)
  have hGtc (m : ℕ) : (∫ t in η..T m, ellipticDysonV ρ z t) =
      ellipticDysonPotential ρ z (T m)-ellipticDysonPotential ρ z η := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le (hT m)] at ht
      exact hasDerivAt_ellipticDysonPotential hρ hρ1 (hη.trans_le ht.1) z
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (hT m)]
      intro t ht
      exact (ellipticDysonV_continuousAt hρ hρ1 (hη.trans_le ht.1) z).continuousWithinAt
  have hErr : Tendsto (fun n => |F n η-ellipticDysonPotential ρ z η|) atTop (nhds 0) := by
    apply approximation_transfer
      (em := fun m n => |(∫ t in η..T m, f n t)-∫ t in η..T m, ellipticDysonV ρ z t|)
      (δ := fun m => (C+ellipticDysonInfinityConstant ρ z)/(T m)^2)
      (fun _ => abs_nonneg _)
    · intro m n
      have hnormal := hnorm n (T m) (hTpos m)
      have hGlo := ellipticDysonPotential_ge_log_height hρ hρ1 (hTpos m) z
      have hGhi := ellipticDysonPotential_infinity_error hρ hρ1 (hTpos m) z
      have htop : |F n (T m)-ellipticDysonPotential ρ z (T m)| ≤
          (C+ellipticDysonInfinityConstant ρ z)/(T m)^2 := by
        rw [add_div]
        have hC : 0 ≤ C/(T m)^2 := hnormal.1.trans hnormal.2
        have hCg : 0 ≤ ellipticDysonInfinityConstant ρ z/(T m)^2 :=
          (sub_nonneg.mpr hGlo).trans hGhi
        apply abs_le.mpr
        constructor <;> linarith
      rw [hFtc n m,hGtc m]
      have hh := abs_sub_le (F n η) (F n (T m)-ellipticDysonPotential ρ z (T m)+
        ellipticDysonPotential ρ z η) (ellipticDysonPotential ρ z η)
      have he1 : |F n η-(F n (T m)-ellipticDysonPotential ρ z (T m)+ellipticDysonPotential ρ z η)| =
          |(F n (T m)-F n η)-(ellipticDysonPotential ρ z (T m)-ellipticDysonPotential ρ z η)| := by
        rw [← abs_neg]
        congr 1
        ring
      have he2 : |F n (T m)-ellipticDysonPotential ρ z (T m)+ellipticDysonPotential ρ z η-
          ellipticDysonPotential ρ z η| = |F n (T m)-ellipticDysonPotential ρ z (T m)| := by
        congr 1
        ring
      rw [he1,he2] at hh
      linarith
    · intro m
      have hh := (height_trace_integral_tendsto f (ellipticDysonV ρ z) hcont hbound hlim hη (hT m)).sub_const
        (∫ t in η..T m, ellipticDysonV ρ z t) |>.abs
      simpa using hh
    · have ht : Tendsto T atTop atTop := by
        dsimp [T]
        have hNat : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := by
          have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1)).add_atTop
            (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop)
          simpa only [add_comm] using hh
        exact tendsto_const_nhds.add_atTop hNat
      have hh := (tendsto_inv_atTop_zero.comp ht).pow 2 |>.const_mul
        (C+ellipticDysonInfinityConstant ρ z)
      simpa [div_eq_mul_inv] using hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hErr)

end EllipticLaw
