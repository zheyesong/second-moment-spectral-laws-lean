module

public import EllipticLaw.Section4.ThirdMultiplierAction
public import EllipticLaw.Section4.EntryCoupling
public import EllipticLaw.Appendix.CenteringBounds

/-! # Third-moment cancellation preserves a convergent entry coupling -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {L M : CenteredUnitLaw}

def thirdCoupledOriginal (p : ℝ × (ℂ × ℂ)) : ℂ := p.2.1
def thirdCoupledValue (p : ℝ × (ℂ × ℂ)) : ℂ := (p.1 : ℂ) * p.2.2

theorem thirdCoupledOriginal_measurePreserving (C : EntryCoupling L M) (m : ℕ) :
    MeasurePreserving thirdCoupledOriginal ((thirdMultiplierLaw m).prod C.law) L.law :=
  C.fst_measurePreserving.comp measurePreserving_snd

theorem thirdCoupledValue_measurePreserving (C : EntryCoupling L M) (m : ℕ) :
    MeasurePreserving thirdCoupledValue ((thirdMultiplierLaw m).prod C.law) (thirdCancelledEntryLaw M m).law := by
  have hP := (MeasurePreserving.id (thirdMultiplierLaw m)).prod C.snd_measurePreserving
  have hM : MeasurePreserving (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2)
      ((thirdMultiplierLaw m).prod M.law) (thirdCancelledEntryLaw M m).law := ⟨by fun_prop, rfl⟩
  exact hM.comp hP

def thirdMultiplierCoupling (C : EntryCoupling L M) (m : ℕ) : EntryCoupling L (thirdCancelledEntryLaw M m) where
  law := ((thirdMultiplierLaw m).prod C.law).map (fun p => (thirdCoupledOriginal p, thirdCoupledValue p))
  probability := (Measure.isProbabilityMeasure_map_iff
    ((thirdCoupledOriginal_measurePreserving C m).measurable.prodMk
      (thirdCoupledValue_measurePreserving C m).measurable).aemeasurable).mpr inferInstance
  fst_law := by
    rw [Measure.map_map measurable_fst ((thirdCoupledOriginal_measurePreserving C m).measurable.prodMk
      (thirdCoupledValue_measurePreserving C m).measurable)]
    exact (thirdCoupledOriginal_measurePreserving C m).map_eq
  snd_law := by
    rw [Measure.map_map measurable_snd ((thirdCoupledOriginal_measurePreserving C m).measurable.prodMk
      (thirdCoupledValue_measurePreserving C m).measurable)]
    exact (thirdCoupledValue_measurePreserving C m).map_eq

theorem thirdMultiplierCoupling_meanSquare_eq (C : EntryCoupling L M) (m : ℕ) :
    (thirdMultiplierCoupling C m).meanSquare =
      ∫ p, ‖thirdCoupledOriginal p - thirdCoupledValue p‖ ^ 2 ∂((thirdMultiplierLaw m).prod C.law) := by
  unfold EntryCoupling.meanSquare thirdMultiplierCoupling
  exact integral_map (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖ ^ 2)
    ((thirdCoupledOriginal_measurePreserving C m).measurable.prodMk
      (thirdCoupledValue_measurePreserving C m).measurable).aemeasurable (by fun_prop)

theorem thirdMultiplierCoupling_meanSquare_bound (C : EntryCoupling L M) (m : ℕ) :
    (thirdMultiplierCoupling C m).meanSquare ≤
      2 * C.meanSquare + 2 * ∫ h : ℝ, (h - 1) ^ 2 ∂thirdMultiplierLaw m := by
  let μ := (thirdMultiplierLaw m).prod C.law
  have hη : MemLp (fun p : ℂ × ℂ => p.2) 2 C.law := M.memLp.comp_measurePreserving C.snd_measurePreserving
  have hδ : MemLp (fun h : ℝ => (h : ℂ) - 1) 2 (thirdMultiplierLaw m) :=
    (thirdMultiplier_complex_memLp m).sub (memLp_const 1)
  have hF : MemLp (fun p : ℝ × (ℂ × ℂ) => p.2.1 - p.2.2) 2 μ := C.difference_memLp.comp_snd (thirdMultiplierLaw m)
  have hG : MemLp (fun p : ℝ × (ℂ × ℂ) => ((p.1 : ℂ) - 1) * p.2.2) 2 μ :=
    independent_product_memLp_two hδ hη
  have hh := mean_square_sub_bound μ hF hG
  have he (p : ℝ × (ℂ × ℂ)) : (p.2.1 - p.2.2) - (((p.1 : ℂ) - 1) * p.2.2) =
      thirdCoupledOriginal p - thirdCoupledValue p := by
    unfold thirdCoupledOriginal thirdCoupledValue
    ring
  simp_rw [he] at hh
  have he₁ : (∫ p : ℝ × (ℂ × ℂ), ‖p.2.1 - p.2.2‖ ^ 2 ∂μ) = C.meanSquare :=
    integral_comp_measurePreserving measurePreserving_snd (memLp_norm_square_integrable C.difference_memLp).aestronglyMeasurable
  have hη₂ : (∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 ∂C.law) = 1 :=
    (integral_comp_measurePreserving C.snd_measurePreserving M.square_integrable.aestronglyMeasurable).trans M.variance
  have he₂ : (∫ p : ℝ × (ℂ × ℂ), ‖((p.1 : ℂ) - 1) * p.2.2‖ ^ 2 ∂μ) =
      ∫ h : ℝ, (h - 1) ^ 2 ∂thirdMultiplierLaw m := by
    calc
      _ = ∫ p : ℝ × (ℂ × ℂ), (p.1 - 1) ^ 2 * ‖p.2.2‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with p
        have hcast : (p.1 : ℂ) - 1 = ((p.1 - 1 : ℝ) : ℂ) := by simp
        rw [norm_mul, mul_pow, hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = (∫ h : ℝ, (h - 1) ^ 2 ∂thirdMultiplierLaw m) * ∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 ∂C.law := by
        simpa only using! (integral_prod_mul (μ := thirdMultiplierLaw m) (ν := C.law)
          (fun h : ℝ => (h - 1) ^ 2) (fun p : ℂ × ℂ => ‖p.2‖ ^ 2))
      _ = _ := by rw [hη₂, mul_one]
  rw [he₁, he₂] at hh
  rw [thirdMultiplierCoupling_meanSquare_eq]
  exact hh

theorem thirdMultiplierCoupling_meanSquare_tendsto_zero (L : CenteredUnitLaw)
    (M : ℕ → CenteredUnitLaw) (C : ∀ m, EntryCoupling L (M m))
    (hC : Tendsto (fun m => (C m).meanSquare) atTop (nhds 0)) :
    Tendsto (fun m => (thirdMultiplierCoupling (C m) m).meanSquare) atTop (nhds 0) := by
  have hh := (hC.const_mul 2).add (thirdMultiplier_meanSquare_tendsto_zero.const_mul 2)
  simp only [mul_zero, add_zero] at hh
  exact squeeze_zero (fun m => (thirdMultiplierCoupling (C m) m).meanSquare_nonneg)
    (fun m => thirdMultiplierCoupling_meanSquare_bound (C m) m) hh

end EllipticLaw.Section4
