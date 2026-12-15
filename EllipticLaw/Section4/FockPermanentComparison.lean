module

public import EllipticLaw.Section4.FockZeroHeightPotential
public import EllipticLaw.Section4.PlanarDysonPermanentComparison
public import EllipticLaw.Section4.ZeroHeightVariationalOptimizer
public import EllipticLaw.Section4.ZeroHeightDysonStability

/-! # Permanent comparison for the actual zero-height CFC operator potential

These results concern the proved CFC potential. The additional identification
of a Brown probability measure with this potential remains a separate theorem.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open MeasureTheory Filter Topology
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem fockZeroHeightLogPotentialRepresentative_off_centers (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i) :
    fockZeroHeightLogPotentialRepresentative S a z =
      zeroHeightDysonPotential S (diagonalActivity a z) hS hz / (2 * Fintype.card ι) := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a,
    dysonProfilePotential_off_centers S a hS z hz]

theorem fockZeroHeightLogPotentialRepresentative_variational_upper (S x : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i) (hx : AdmissibleEdgeProfile S x) :
    edgeVariationalFunctional S (diagonalActivity a z) x ≤
      (2 * Fintype.card ι) * fockZeroHeightLogPotentialRepresentative S a z := by
  rw [fockZeroHeightLogPotentialRepresentative_off_centers S hS a z hz]
  have hN : (2 * Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hN]
  exact zeroHeightDysonPotential_variational_upper hS hz hx

theorem fockZeroHeightLogPotentialRepresentative_le_permanent (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i) :
    fockZeroHeightLogPotentialRepresentative S a z ≤ permanentPressure S a z := by
  rw [fockZeroHeightLogPotentialRepresentative_off_centers S hS a z hz]
  exact div_le_div_of_nonneg_right (zeroHeightDysonPotential_le_log_permanent S _ hS hz) (by positivity)

theorem fockZeroHeightLogPotentialRepresentative_le_permanent_ae (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), fockZeroHeightLogPotentialRepresentative S a z ≤ permanentPressure S a z := by
  rw [fockZeroHeightLogPotentialRepresentative_eq_dyson S hS a]
  exact dysonProfilePotential_le_permanentPressure_ae S a hS

theorem uniform_planarLocalDistance_permanent_fock_small (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin (n + 1) → ℂ,
      planarLocalDistance (permanentPressure (S.S n) a)
        (fockZeroHeightLogPotentialRepresentative (S.S n) a) T ≤ ε := by
  simpa only [fockZeroHeightLogPotentialRepresentative_eq_dyson _ (S.nonneg _) _] using
    uniform_planarLocalDistance_permanent_dyson_small S hS hlog T hε

theorem planarLocalDistance_permanent_fock_tendsto (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (T : ℝ) :
    Tendsto (fun n => planarLocalDistance (permanentPressure (S.S n) (a n))
      (fockZeroHeightLogPotentialRepresentative (S.S n) (a n)) T) atTop (nhds 0) := by
  simpa only [fockZeroHeightLogPotentialRepresentative_eq_dyson _ (S.nonneg _) _] using
    planarLocalDistance_permanent_dyson_tendsto S hS hlog a T

theorem fockZeroHeightLogPotentialRepresentative_profile_mono (S T : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hST : ∀ i j, S i j ≤ T i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i) :
    fockZeroHeightLogPotentialRepresentative S a z ≤ fockZeroHeightLogPotentialRepresentative T a z := by
  rw [fockZeroHeightLogPotentialRepresentative_off_centers S hS a z hz,
    fockZeroHeightLogPotentialRepresentative_off_centers T (fun i j => (hS i j).trans (hST i j)) a z hz]
  exact div_le_div_of_nonneg_right (zeroHeightDysonPotential_profile_mono S T _ hS hST hz) (by positivity)

theorem fockZeroHeightLogPotentialRepresentative_activity_bounds (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a b : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i)
    (hab : ∀ i, diagonalActivity a z i ≤ diagonalActivity b z i) :
    0 ≤ fockZeroHeightLogPotentialRepresentative S b z - fockZeroHeightLogPotentialRepresentative S a z ∧
      fockZeroHeightLogPotentialRepresentative S b z - fockZeroHeightLogPotentialRepresentative S a z ≤
        (∑ i, Real.log (diagonalActivity b z i / diagonalActivity a z i)) / (2 * Fintype.card ι) := by
  rw [fockZeroHeightLogPotentialRepresentative_off_centers S hS a z hz,
    fockZeroHeightLogPotentialRepresentative_off_centers S hS b z (fun i => (hz i).trans_le (hab i)),
    ← sub_div]
  have h := zeroHeightDysonPotential_activity_ratio_bounds S _ _ hS hz hab
  exact ⟨div_nonneg h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

theorem fockZeroHeightLogPotentialRepresentative_rescaling_bounds (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (a : ι → ℂ) (z : ℂ)
    (hz : ∀ i, 0 < diagonalActivity a z i) (r c : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ fockZeroHeightLogPotentialRepresentative S a z -
      fockZeroHeightLogPotentialRepresentative (rescaleProfile S r c) a z ∧
    fockZeroHeightLogPotentialRepresentative S a z -
      fockZeroHeightLogPotentialRepresentative (rescaleProfile S r c) a z ≤
        rescalingTotal r c / (2 * Fintype.card ι) := by
  rw [fockZeroHeightLogPotentialRepresentative_off_centers S hS a z hz,
    fockZeroHeightLogPotentialRepresentative_off_centers (rescaleProfile S r c) (rescaleProfile_nonneg S hS r c) a z hz,
    ← sub_div]
  have h := zeroHeightDysonPotential_rescaling_bounds S _ hS hz r c hr hc
  exact ⟨div_nonneg h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

end EllipticLaw.Section4
