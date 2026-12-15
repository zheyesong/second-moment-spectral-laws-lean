module

public import EllipticLaw.Section5.LocalL1Sandwich
public import EllipticLaw.Section5.SymmetricProfileSequences

/-! # Monotonicity of the permanent pressure away from the finite diagonal set -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem permanentPressure_planarLocallyIntegrable (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℂ) : PlanarLocallyIntegrable (permanentPressure S a) := by
  intro R
  exact (permanentPressure_integrableOn_ball S a hS (R + 1)).mono_set
    (Metric.closedBall_subset_ball (by linarith))

theorem permanentPressure_profile_order (S T : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (hST : ∀ i j, S i j ≤ T i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i) :
    permanentPressure S a z ≤ permanentPressure T a z := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (activity_permanent_pos S _ hS hz)
  apply permanent_mono _ _ (activityMatrix_nonneg S _ hS (fun i => (hz i).le))
  intro i j
  change S i j + _ ≤ T i j + _
  exact add_le_add (hST i j) (le_refl _)

theorem permanentPressure_symmetric_sandwich_ae (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ),
      permanentPressure (lowerSymmetricProfile S) a z ≤ permanentPressure S a z ∧
      permanentPressure S a z ≤ permanentPressure (upperSymmetricProfile S) a z := by
  filter_upwards [ae_diagonalActivity_pos a] with z hz
  exact ⟨permanentPressure_profile_order _ _ (symmetricProfiles_nonneg hS).1
    (fun i j => (symmetricProfile_sandwich S i j).1) a z hz,
    permanentPressure_profile_order _ _ hS
      (fun i j => (symmetricProfile_sandwich S i j).2.1) a z hz⟩

end EllipticLaw.Section5
