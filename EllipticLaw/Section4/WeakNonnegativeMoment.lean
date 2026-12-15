module

public import EllipticLaw.Section4.WeakLogPotentialConvergence

/-! # A nonnegative continuous moment bound passes to a weak limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem weak_nonnegative_moment_bound (μ : ℕ → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto μ atTop (nhds ν)) (F : ℂ → ℝ) (hF : Continuous F) (hNonneg : ∀ w, 0 ≤ F w)
    (hi : ∀ n, Integrable F (μ n)) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ᶠ n in atTop, (∫ w, F w ∂(μ n : Measure ℂ)) ≤ C) :
    Integrable F ν ∧ (∫ w, F w ∂(ν : Measure ℂ)) ≤ C := by
  let G := fun k : ℕ => fun w : ℂ => min (k : ℝ) (F w)
  have hGnn (k : ℕ) (w : ℂ) : 0 ≤ G k w := le_min (Nat.cast_nonneg k) (hNonneg w)
  have hGcont (k : ℕ) : Continuous (G k) := continuous_const.min hF
  have hGnorm (k : ℕ) (w : ℂ) : ‖G k w‖ ≤ (k : ℝ) := by
    rw [Real.norm_of_nonneg (hGnn k w)]
    exact min_le_left _ _
  have hGi (κ : ProbabilityMeasure ℂ) (k : ℕ) : Integrable (G k) κ :=
    (integrable_const (k : ℝ)).mono' (hGcont k).measurable.aestronglyMeasurable (ae_of_all _ (hGnorm k))
  let gTest := fun k : ℕ => BoundedContinuousFunction.ofNormedAddCommGroup (G k) (hGcont k) (k : ℝ) (hGnorm k)
  have hGb (k : ℕ) : (∫ w, G k w ∂(ν : Measure ℂ)) ≤ C := by
    have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) (gTest k)
    apply le_of_tendsto hT
    filter_upwards [hBound] with n hn
    exact (integral_mono (hGi (μ n) k) (hi n) (fun w => min_le_right (k : ℝ) (F w))).trans hn
  have hSup (w : ℂ) : ENNReal.ofReal (F w) = ⨆ k : ℕ, ENNReal.ofReal (G k w) := by
    apply le_antisymm
    · obtain ⟨k, hk⟩ := exists_nat_ge (F w)
      apply le_iSup_of_le k
      simp only [G, min_eq_right hk]
      exact le_rfl
    · apply iSup_le
      intro k
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hLin : (∫⁻ w, ENNReal.ofReal (F w) ∂(ν : Measure ℂ)) ≤ ENNReal.ofReal C := by
    simp_rw [hSup]
    rw [lintegral_iSup (fun k => (hGcont k).measurable.ennreal_ofReal) (fun k l hkl w =>
      ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast hkl) le_rfl))]
    apply iSup_le
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi ν k) (ae_of_all _ (hGnn k))]
    exact ENNReal.ofReal_le_ofReal (hGb k)
  have hInt : Integrable F ν := ⟨hF.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hNonneg)).mpr (hLin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hNonneg)] at hLin
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hLin

end EllipticLaw.Section4
