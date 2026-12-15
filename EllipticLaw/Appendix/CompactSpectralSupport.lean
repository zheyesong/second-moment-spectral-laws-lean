module

public import EllipticLaw.Appendix.MatchingRootMeasure
public import EllipticLaw.Appendix.EmpiricalSpectralMeasure
public import EllipticLaw.Appendix.EllipticPotentialIntegrability

/-! # Compact support bounds for the actual spectral and target measures -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ae_multisetDiracMeasure_norm_le_sum (s : Multiset ℂ) :
    ∀ᵐ w ∂multisetDiracMeasure s, ‖w‖ ≤ (s.map norm).sum := by
  apply ae_multisetDiracMeasure_of_mem
  intro w hw
  exact Multiset.single_le_sum (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg v) _ (Multiset.mem_map.mpr ⟨w, hw, rfl⟩)

theorem empiricalEigenvalueMeasure_exists_ae_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ∃ M : ℝ, ∀ᵐ w ∂empiricalEigenvalueMeasure A, ‖w‖ ≤ M := by
  refine ⟨(A.charpoly.roots.map norm).sum, ?_⟩
  change ∀ᵐ w ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • multisetDiracMeasure A.charpoly.roots), _
  exact Measure.ae_smul_measure (ae_multisetDiracMeasure_norm_le_sum _) _

theorem ae_horizontalEllipticMeasure_norm_le_three {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ᵐ w ∂horizontalEllipticMeasure ρ, ‖w‖ ≤ 3 := by
  filter_upwards [ae_horizontalEllipticMeasure_mem_ellipse ρ] with w hw
  have hh := ellipse_subset_closedBall_three hρ hρ1 hw
  simpa only [Metric.mem_closedBall, dist_zero_right] using! hh

end EllipticLaw
