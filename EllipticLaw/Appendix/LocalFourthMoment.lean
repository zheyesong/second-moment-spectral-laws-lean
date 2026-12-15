module

public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz
public import EllipticLaw.Appendix.SummableMomentConvergence

/-! # The local L1 fourth-moment and almost-sure concentration step

The finite-measure Holder bound is proved by two Cauchy--Schwarz inequalities.
Tonelli/Fubini then transfers pointwise fourth moments to local L1 fourth
moments. Summability gives almost-sure convergence under arbitrary couplings.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem integrable_of_fourth_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (h4 : Integrable (fun x => f x ^ 4) μ) :
    Integrable f μ := by
  apply ((integrable_const (2 : ℝ)).add h4).mono hf
  filter_upwards [] with x
  simp only [Real.norm_eq_abs]
  change |f x| ≤ |2 + f x ^ 4|
  rw [abs_of_nonneg (show 0 ≤ 2 + f x ^ 4 by positivity)]
  nlinarith [sq_nonneg (|f x| - 1), sq_nonneg (f x ^ 2 - 1), sq_abs (f x)]

theorem integral_abs_fourth_le_mass_cubed {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (h4 : Integrable (fun x => f x ^ 4) μ) :
    (∫ x, |f x| ∂μ) ^ 4 ≤ μ.real Set.univ ^ 3 * ∫ x, f x ^ 4 ∂μ := by
  have h2 : Integrable (fun x => f x ^ 2) μ := by
    apply ((integrable_const (1 : ℝ)).add h4).mono_nonneg
      (hf.aestronglyMeasurable.pow 2) (ae_of_all μ (fun x => sq_nonneg _))
    filter_upwards [] with x
    change f x ^ 2 ≤ 1 + f x ^ 4
    nlinarith [sq_nonneg (f x ^ 2 - 1)]
  have ha := integral_square_le_mass_mul_square_integral μ hf.abs
    (show Integrable (fun x => |f x| ^ 2) μ by simpa only [sq_abs] using! h2)
  simp only [sq_abs] at ha
  have hb := integral_square_le_mass_mul_square_integral μ h2
    (show Integrable (fun x => (f x ^ 2) ^ 2) μ by simpa only [← pow_mul] using! h4)
  simp only [← pow_mul] at hb
  calc
    _ = ((∫ x, |f x| ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ (μ.real Set.univ * ∫ x, f x ^ 2 ∂μ) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) ha 2
    _ = μ.real Set.univ ^ 2 * (∫ x, f x ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ μ.real Set.univ ^ 2 * (μ.real Set.univ * ∫ x, f x ^ 4 ∂μ) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by ring

theorem local_L1_fourth_moment {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : Ω × Z → ℝ} (hF : Measurable F)
    (h4 : Integrable (fun p => F p ^ 4) (μ.prod ν)) :
    Integrable (fun x => (∫ z, |F (x, z)| ∂ν) ^ 4) μ ∧
      (∫ x, (∫ z, |F (x, z)| ∂ν) ^ 4 ∂μ) ≤
        ν.real Set.univ ^ 3 * ∫ z, (∫ x, F (x, z) ^ 4 ∂μ) ∂ν := by
  have hi := integrable_of_fourth_power (μ.prod ν) hF.aestronglyMeasurable h4
  have hm : Measurable (fun x => (∫ z, |F (x, z)| ∂ν) ^ 4) :=
    (hF.abs.stronglyMeasurable.integral_prod_right'.measurable).pow_const 4
  have hp : ∀ᵐ x ∂μ, (∫ z, |F (x, z)| ∂ν) ^ 4 ≤
      ν.real Set.univ ^ 3 * ∫ z, F (x, z) ^ 4 ∂ν := by
    filter_upwards [hi.prod_right_ae, h4.prod_right_ae] with x hix h4x
    exact integral_abs_fourth_le_mass_cubed ν hix h4x
  have hd : Integrable (fun x => ν.real Set.univ ^ 3 * ∫ z, F (x, z) ^ 4 ∂ν) μ :=
    h4.integral_prod_left.const_mul _
  have hint : Integrable (fun x => (∫ z, |F (x, z)| ∂ν) ^ 4) μ :=
    hd.mono_nonneg hm.aestronglyMeasurable (ae_of_all μ (fun x => by positivity)) hp
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ x, ν.real Set.univ ^ 3 * ∫ z, F (x, z) ^ 4 ∂ν ∂μ :=
      integral_mono_ae hint hd hp
    _ = ν.real Set.univ ^ 3 * ∫ z, (∫ x, F (x, z) ^ 4 ∂μ) ∂ν := by
      rw [integral_const_mul]
      congr 1
      exact integral_integral_swap h4

theorem local_L1_fourth_moment_rate {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : Ω × Z → ℝ} (hF : Measurable F)
    (h4 : Integrable (fun p => F p ^ 4) (μ.prod ν)) {C : ℝ}
    (hb : ∀ᵐ z ∂ν, (∫ x, F (x, z) ^ 4 ∂μ) ≤ C) :
    Integrable (fun x => (∫ z, |F (x, z)| ∂ν) ^ 4) μ ∧
      (∫ x, (∫ z, |F (x, z)| ∂ν) ^ 4 ∂μ) ≤ ν.real Set.univ ^ 4 * C := by
  have hh := local_L1_fourth_moment μ ν hF h4
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hj := integral_mono_ae h4.integral_prod_right (integrable_const C) hb
  simp only [integral_const, smul_eq_mul] at hj
  calc
    _ ≤ ν.real Set.univ ^ 3 * (ν.real Set.univ * C) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by ring

theorem ae_local_L1_zero_of_fourth_moment_rate
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) (ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : ℕ → Ω × Z → ℝ) (C : ℝ) (hF : ∀ n, Measurable (F n))
    (h4 : ∀ n, Integrable (fun p => F n p ^ 4) (μ.prod ν))
    (hb : ∀ n, ∀ᵐ z ∂ν, (∫ x, F n (x, z) ^ 4 ∂μ) ≤ C / (n + 1 : ℝ) ^ 2) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun n => ∫ z, |F n (x, z)| ∂ν)
      Filter.atTop (nhds 0) := by
  apply ae_tendsto_zero_of_fourth_moment_rate μ _ (ν.real Set.univ ^ 4 * C)
  · intro n
    exact (local_L1_fourth_moment_rate μ ν (hF n) (h4 n) (hb n)).1
  · intro n
    have hh := (local_L1_fourth_moment_rate μ ν (hF n) (h4 n) (hb n)).2
    simpa only [mul_div_assoc] using! hh

end EllipticLaw
