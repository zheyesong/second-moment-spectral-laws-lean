module

public import EllipticLaw.Section5.MarkedPlaneTrees
public import EllipticLaw.Section5.ProfileSymmetrization

/-! # Stability of rooted plane-tree weights under symmetric sandwich profiles -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lowerSymmetricProfile_row_bound (S : Profile ι) {M : ℝ}
    (hRows : ∀ i, (∑ j, S i j) ≤ M) (i : ι) : (∑ j, lowerSymmetricProfile S i j) ≤ M :=
  (Finset.sum_le_sum (fun j _ => min_le_left (S i j) (S j i))).trans (hRows i)

theorem mean_lower_average_gap (S : Profile ι) :
    averageProfileDifference (meanSymmetricProfile S) (lowerSymmetricProfile S) = normalizedAsymmetry S / 2 := by
  have hGap (i j : ι) : |meanSymmetricProfile S i j - lowerSymmetricProfile S i j| =
      |S i j - S j i| / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (symmetricProfile_sandwich S i j).2.2.1),
      (symmetricProfiles_pointwise_gap S i j).1]
  unfold averageProfileDifference normalizedAsymmetry
  simp_rw [hGap, ← Finset.sum_div]
  ring

theorem mean_upper_average_gap (S : Profile ι) :
    averageProfileDifference (meanSymmetricProfile S) (upperSymmetricProfile S) = normalizedAsymmetry S / 2 := by
  have hGap (i j : ι) : |meanSymmetricProfile S i j - upperSymmetricProfile S i j| =
      |S i j - S j i| / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (symmetricProfile_sandwich S i j).2.2.2),
      (symmetricProfiles_pointwise_gap S i j).2]
  unfold averageProfileDifference normalizedAsymmetry
  simp_rw [hGap, ← Finset.sum_div]
  ring

theorem markedPlaneWeight_stability_of_symmetric (S T : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hT : ∀ i j, 0 ≤ T i j) (hSym : ∀ i j, T i j = T j i)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRowsS : ∀ i, (∑ j, S i j) ≤ M) (hRowsT : ∀ i, (∑ j, T i j) ≤ M)
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A) (t : MarkedPlaneTree) :
    ‖markedPlaneWeight t S a - markedPlaneWeight t T a‖ ≤
      markedPlaneStabilityConstant M A t * averageProfileDifference S T := by
  have hColsT (j : ι) : (∑ i, T i j) ≤ M := by
    calc
      _ = ∑ i, T j i := Finset.sum_congr rfl (fun i _ => hSym i j)
      _ ≤ _ := hRowsT j
  exact markedPlaneWeight_stability S T hS hT hM hA hRowsS hRowsT hColsT a ha t

theorem markedPlaneWeight_symmetric_sandwich_error (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hRows : ∀ i, (∑ j, S i j) ≤ M) (hCols : ∀ j, (∑ i, S i j) ≤ M)
    (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ A) (t : MarkedPlaneTree) :
    ‖markedPlaneWeight t (meanSymmetricProfile S) a - markedPlaneWeight t (lowerSymmetricProfile S) a‖ ≤
        markedPlaneStabilityConstant (2 * M) A t * normalizedAsymmetry S / 2 ∧
      ‖markedPlaneWeight t (meanSymmetricProfile S) a - markedPlaneWeight t (upperSymmetricProfile S) a‖ ≤
        markedPlaneStabilityConstant (2 * M) A t * normalizedAsymmetry S / 2 := by
  have hNonneg := symmetricProfiles_nonneg hS
  have hMean (i : ι) : (∑ j, meanSymmetricProfile S i j) ≤ 2 * M :=
    (meanSymmetricProfile_row_bound S hRows hCols i).trans (by linarith)
  have hLower (i : ι) : (∑ j, lowerSymmetricProfile S i j) ≤ 2 * M :=
    (lowerSymmetricProfile_row_bound S hRows i).trans (by linarith)
  have hLow := markedPlaneWeight_stability_of_symmetric (meanSymmetricProfile S) (lowerSymmetricProfile S)
    hNonneg.2.1 hNonneg.1 (lowerSymmetricProfile_symmetric S) (by positivity) hA hMean hLower a ha t
  have hUp := markedPlaneWeight_stability_of_symmetric (meanSymmetricProfile S) (upperSymmetricProfile S)
    hNonneg.2.1 hNonneg.2.2 (upperSymmetricProfile_symmetric S) (by positivity) hA hMean
    (upperSymmetricProfile_row_bound hS hRows hCols) a ha t
  rw [mean_lower_average_gap] at hLow
  rw [mean_upper_average_gap] at hUp
  exact ⟨hLow.trans_eq (by ring), hUp.trans_eq (by ring)⟩

end EllipticLaw.Section5
