module

public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz
public import EllipticLaw.Appendix.EntropyOscillation

/-! # Appendix A.5: one-dimensional oscillation is controlled by derivative energy -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem interval_difference_square_energy_of_le {f g : ℝ → ℝ}
    (hg : Continuous g) (hderiv : ∀ t, HasDerivAt f (g t) t)
    {A B x y : ℝ} (hx : x ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) (hxy : x ≤ y) :
    (f x - f y) ^ 2 ≤ (B - A) * ∫ t in Set.Icc A B, g t ^ 2 := by
  have hi : IntegrableOn g (Set.Icc x y) := hg.continuousOn.integrableOn_Icc
  have hi2 : IntegrableOn (fun t => g t ^ 2) (Set.Icc x y) := (hg.pow 2).continuousOn.integrableOn_Icc
  have hb2 : IntegrableOn (fun t => g t ^ 2) (Set.Icc A B) := (hg.pow 2).continuousOn.integrableOn_Icc
  have hcs := integral_square_le_mass_mul_square_integral (volume.restrict (Set.Icc x y)) hi hi2
  have hmass : (volume.restrict (Set.Icc x y)).real Set.univ = y - x := by
    rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  rw [hmass, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hg.intervalIntegrable x y)] at hcs
  have hsub : Set.Icc x y ⊆ Set.Icc A B := Set.Icc_subset_Icc hx.1 hy.2
  have hI := integral_mono_measure (Measure.restrict_mono_set volume hsub)
    (ae_of_all (volume.restrict (Set.Icc A B)) (fun t => sq_nonneg (g t))) hb2
  calc
    _ = (f y - f x) ^ 2 := by ring
    _ ≤ (y - x) * ∫ t in Set.Icc x y, g t ^ 2 := hcs
    _ ≤ (B - A) * ∫ t in Set.Icc A B, g t ^ 2 :=
      mul_le_mul (by linarith [hx.1, hy.2]) hI (integral_nonneg (fun _ => sq_nonneg _)) (by linarith [hx.1, hx.2])

theorem interval_difference_square_energy {f g : ℝ → ℝ}
    (hg : Continuous g) (hderiv : ∀ t, HasDerivAt f (g t) t)
    {A B x y : ℝ} (hx : x ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) :
    (f x - f y) ^ 2 ≤ (B - A) * ∫ t in Set.Icc A B, g t ^ 2 := by
  rcases le_total x y with hxy | hyx
  · exact interval_difference_square_energy_of_le hg hderiv hx hy hxy
  · have hh := interval_difference_square_energy_of_le hg hderiv hy hx hyx
    nlinarith

end EllipticLaw
