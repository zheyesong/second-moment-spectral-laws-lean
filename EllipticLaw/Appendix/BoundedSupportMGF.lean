module

public import EllipticLaw.Appendix.LogSobolevPerturbation

/-! # Moment generating functions of continuous observables on bounded supports -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem continuous_bounded_support_integrableExpSet {d : ℕ}
    (μ : Measure (Coordinates d)) [IsFiniteMeasure μ] {B : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) {F : Coordinates d → ℝ} (hF : Continuous F) :
    integrableExpSet F μ = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq]
  exact continuous_integrable_of_ae_norm_le μ hs (Real.continuous_exp.comp (continuous_const.mul hF))

theorem continuous_bounded_support_log_mgf_hasDerivAt {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) {F : Coordinates d → ℝ} (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun s => Real.log (mgf F μ s))
      ((∫ x, F x * Real.exp (t * F x) ∂μ) / mgf F μ t) t := by
  have ht : t ∈ interior (integrableExpSet F μ) := by
    simp [continuous_bounded_support_integrableExpSet μ hs hF]
  exact (hasDerivAt_mgf ht).log
    (mgf_pos (interior_subset (s := integrableExpSet F μ) ht)).ne'

theorem continuous_bounded_support_exponential_entropy {d : ℕ}
    (μ : Measure (Coordinates d)) [IsProbabilityMeasure μ] {B : ℝ}
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ B) {F : Coordinates d → ℝ} (hF : Continuous F) (t : ℝ) :
    functionalEntropy μ (fun x => Real.exp (t * F x)) =
      t * (∫ x, F x * Real.exp (t * F x) ∂μ) - mgf F μ t * Real.log (mgf F μ t) := by
  unfold functionalEntropy mgf
  simp_rw [Real.log_exp]
  have hint : Integrable (fun x => F x * Real.exp (t * F x)) μ :=
    continuous_integrable_of_ae_norm_le μ hs
      (hF.mul (Real.continuous_exp.comp (continuous_const.mul hF)))
  have he : (fun x => Real.exp (t * F x) * (t * F x)) =
      (fun x => t * (F x * Real.exp (t * F x))) := by
    funext x
    ring
  rw [he, integral_const_mul]

end EllipticLaw
