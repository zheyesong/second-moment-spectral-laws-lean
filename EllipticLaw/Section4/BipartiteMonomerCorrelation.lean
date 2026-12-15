module

public import EllipticLaw.Section4.MonomerCovarianceRecurrence

/-! # Bipartite monomer correlations from simultaneous vertex-deletion induction

The covariance defect is nonnegative between opposite color classes and
nonpositive within one class. The proof uses only the finite deletion identity;
it needs no stability-preserver theorem or alternating-path construction.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [LinearOrder ι]

theorem monomerCovariance_bipartite_signs (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (hS : ∀ i j, 0 ≤ S i j) (color : ι → Bool)
    (hBi : ∀ i j, color i = color j → S i j = 0) (m : ι → ℝ) (J : Finset ι) :
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      (color i = color j → monomerCovarianceDefect S m J i j ≤ 0) ∧
      (color i ≠ color j → 0 ≤ monomerCovarianceDefect S m J i j) := by
  classical
  refine Finset.strongInductionOn J ?_
  intro J ih i hi j hj hij
  have hIH := ih (J.erase i) (Finset.erase_ssubset hi)
  have hjA : j ∈ J.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  have hRec := monomerCovarianceDefect_recurrence S hsym m J i j hi hj hij
  constructor
  · intro hColor
    have hSum : 0 ≤ ∑ k ∈ (J.erase i).erase j,
        S i k * monomerCovarianceDefect S m (J.erase i) k j := by
      apply Finset.sum_nonneg
      intro k hk
      obtain ⟨hkj, hkA⟩ := Finset.mem_erase.mp hk
      by_cases hz : S i k = 0
      · simp only [hz, zero_mul, le_refl]
      · have hki : color k ≠ color i := fun h => hz (hBi i k h.symm)
        have hkjColor : color k ≠ color j := fun h => hki (h.trans hColor.symm)
        exact mul_nonneg (hS i k) ((hIH k hkA j hjA hkj).2 hkjColor)
    rw [hRec, hBi i j hColor, zero_mul, zero_sub]
    exact neg_nonpos.mpr hSum
  · intro hColor
    have hSum : (∑ k ∈ (J.erase i).erase j,
        S i k * monomerCovarianceDefect S m (J.erase i) k j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k hk
      obtain ⟨hkj, hkA⟩ := Finset.mem_erase.mp hk
      by_cases hz : S i k = 0
      · simp only [hz, zero_mul, le_refl]
      · have hikColor : color i ≠ color k := fun h => hz (hBi i k h)
        have hkjColor : color k = color j := by
          cases hiC : color i <;> cases hjC : color j <;> cases hkC : color k <;> simp_all
        exact mul_nonpos_of_nonneg_of_nonpos (hS i k) ((hIH k hkA j hjA hkj).1 hkjColor)
    rw [hRec]
    exact sub_nonneg.mpr (hSum.trans (mul_nonneg (hS i j) (sq_nonneg _)))

theorem bipartite_monomer_opposite_defect_nonneg (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (hS : ∀ i j, 0 ≤ S i j) (color : ι → Bool)
    (hBi : ∀ i j, color i = color j → S i j = 0) (m : ι → ℝ) (J : Finset ι)
    (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hColor : color i ≠ color j) :
    0 ≤ monomerCovarianceDefect S m J i j :=
  (monomerCovariance_bipartite_signs S hsym hS color hBi m J i hi j hj
    (fun h => hColor (congrArg color h))).2 hColor

theorem bipartite_monomer_cross_correlation (S : Profile ι) (hsym : ∀ i j, S i j = S j i)
    (hS : ∀ i j, 0 ≤ S i j) (color : ι → Bool)
    (hBi : ∀ i j, color i = color j → S i j = 0) (m : ι → ℝ) (J : Finset ι)
    (i j : ι) (hi : i ∈ J) (hj : j ∈ J) (hColor : color i ≠ color j) :
    monomerMatchingPartition S m (J.erase i) * monomerMatchingPartition S m (J.erase j) ≤
      monomerMatchingPartition S m J * monomerMatchingPartition S m ((J.erase i).erase j) := by
  have hh := bipartite_monomer_opposite_defect_nonneg S hsym hS color hBi m J i j hi hj hColor
  exact sub_nonneg.mp hh

end EllipticLaw.Section4
