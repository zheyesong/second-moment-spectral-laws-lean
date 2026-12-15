module

public import EllipticLaw.Section4.PhaseRowAffine

/-! # Finite moments of phase polynomials for bounded entries -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sample_entries_ae_bounded (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ z ∂L.law, ‖z‖ ≤ R) :
    ∀ᵐ x ∂sampleMeasure L ι, ∀ i j, ‖x i j‖ ≤ R := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  exact ((measurePreserving_eval (fun _ : ι => L.law) j).comp
    (measurePreserving_eval (fun _ : ι => rowMeasure L ι) i)).quasiMeasurePreserving.ae hR

theorem randomPolynomialValue_norm_bound (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) {R : ℝ} (x : SampleSpace ι) (hx : ∀ i j, ‖x i j‖ ≤ R) :
    ‖randomPolynomialValue w S a z x‖ ≤
      ∑ σ : Equiv.Perm ι, ∏ i, (‖z - a i‖ + Real.sqrt (S i (σ i)) * R) := by
  rw [randomPolynomialValue_eq_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  rw [norm_mul, w.unit_modulus, one_mul]
  unfold permutationTerm
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  unfold rowEntry
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split_ifs <;> simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hx i (σ i)) (Real.sqrt_nonneg _)

theorem randomPolynomialValue_norm_power_integrable (L : CenteredUnitLaw) {R : ℝ}
    (hR : ∀ᵐ z ∂L.law, ‖z‖ ≤ R) (w : PermutationPhases ι) (S : Profile ι)
    (a : ι → ℂ) (z : ℂ) (p : ℕ) :
    Integrable (fun x => ‖randomPolynomialValue w S a z x‖ ^ p) (sampleMeasure L ι) := by
  let K := ∑ σ : Equiv.Perm ι, ∏ i, (‖z - a i‖ + Real.sqrt (S i (σ i)) * R)
  apply (integrable_const (K ^ p)).mono'
    ((randomPolynomialValue_continuous w S a z).measurable.norm.pow_const p).aestronglyMeasurable
  filter_upwards [sample_entries_ae_bounded L hR] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (randomPolynomialValue_norm_bound w S a z x hx) p

end EllipticLaw.Section4
