module

public import EllipticLaw.Section5.SymmetricMarkedTreeWeakLimit
public import EllipticLaw.Section5.SymmetricPlaneTreePerturbation

/-! # Symmetric lower, mean and upper profile sequences preserve the paper bounds -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def lowerSymmetricSequence (S : GeneralProfileSequence) : GeneralProfileSequence where
  S n := lowerSymmetricProfile (S.S n)
  nonneg n := (symmetricProfiles_nonneg (S.nonneg n)).1

def meanSymmetricSequence (S : GeneralProfileSequence) : GeneralProfileSequence where
  S n := meanSymmetricProfile (S.S n)
  nonneg n := (symmetricProfiles_nonneg (S.nonneg n)).2.1

def upperSymmetricSequence (S : GeneralProfileSequence) : GeneralProfileSequence where
  S n := upperSymmetricProfile (S.S n)
  nonneg n := (symmetricProfiles_nonneg (S.nonneg n)).2.2

theorem symmetric_sequences_vanishing (S : GeneralProfileSequence) (hDiff : VanishingMaxEntry S) :
    VanishingMaxEntry (lowerSymmetricSequence S) ∧ VanishingMaxEntry (meanSymmetricSequence S) ∧
      VanishingMaxEntry (upperSymmetricSequence S) := by
  obtain ⟨ε, hε, hLim⟩ := hDiff
  exact ⟨⟨ε, fun n => (symmetricProfiles_entry_cap (hε n)).1, hLim⟩,
    ⟨ε, fun n => (symmetricProfiles_entry_cap (hε n)).2.1, hLim⟩,
    ⟨ε, fun n => (symmetricProfiles_entry_cap (hε n)).2.2, hLim⟩⟩

theorem symmetric_sequence_column_bound (S : GeneralProfileSequence)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) {M : ℝ}
    (hRows : ∀ n i, (∑ j, S.S n i j) ≤ M) : ∀ n j, (∑ i, S.S n i j) ≤ M := by
  intro n j
  calc
    _ = ∑ i, S.S n j i := Finset.sum_congr rfl (fun i _ => hSym n i j)
    _ ≤ M := hRows n j

theorem markedTree_limits_mean_sequence (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a) :
    MarkedTreeWeightConvergence (meanSymmetricSequence S) a := by
  intro m G hG k ℓ
  obtain ⟨c, hc⟩ := hMarked m G hG k ℓ
  refine ⟨c, ?_⟩
  simpa only [meanSymmetricSequence, meanSymmetricProfile_eq_of_symmetric _
    (meanSymmetricProfile_symmetric _)] using hc

theorem symmetric_sequence_average_gaps (S : GeneralProfileSequence)
    (hAsym : AsymptoticallySymmetric S) :
    Tendsto (fun n => averageProfileDifference ((meanSymmetricSequence S).S n)
      ((lowerSymmetricSequence S).S n)) atTop (nhds 0) ∧
    Tendsto (fun n => averageProfileDifference ((meanSymmetricSequence S).S n)
      ((upperSymmetricSequence S).S n)) atTop (nhds 0) := by
  have h := hAsym.div_const 2
  rw [zero_div] at h
  exact ⟨by simpa only [meanSymmetricSequence, lowerSymmetricSequence, mean_lower_average_gap] using h,
    by simpa only [meanSymmetricSequence, upperSymmetricSequence, mean_upper_average_gap] using h⟩

end EllipticLaw.Section5
