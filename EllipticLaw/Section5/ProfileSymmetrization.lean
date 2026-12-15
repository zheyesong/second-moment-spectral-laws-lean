module

public import EllipticLaw.Section4.LogarithmicRowTails

/-! # The lower, mean and upper symmetric profiles in the tree-criterion sandwich -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def lowerSymmetricProfile (S : Profile ι) : Profile ι := fun i j => min (S i j) (S j i)
def meanSymmetricProfile (S : Profile ι) : Profile ι := fun i j => (S i j + S j i) / 2
def upperSymmetricProfile (S : Profile ι) : Profile ι := fun i j => max (S i j) (S j i)

theorem lowerSymmetricProfile_symmetric (S : Profile ι) (i j : ι) :
    lowerSymmetricProfile S i j = lowerSymmetricProfile S j i := min_comm _ _

theorem meanSymmetricProfile_symmetric (S : Profile ι) (i j : ι) :
    meanSymmetricProfile S i j = meanSymmetricProfile S j i := by
  unfold meanSymmetricProfile
  rw [add_comm]

theorem upperSymmetricProfile_symmetric (S : Profile ι) (i j : ι) :
    upperSymmetricProfile S i j = upperSymmetricProfile S j i := max_comm _ _

theorem symmetricProfile_sandwich (S : Profile ι) (i j : ι) :
    lowerSymmetricProfile S i j ≤ S i j ∧ S i j ≤ upperSymmetricProfile S i j ∧
      lowerSymmetricProfile S i j ≤ meanSymmetricProfile S i j ∧
      meanSymmetricProfile S i j ≤ upperSymmetricProfile S i j := by
  dsimp [lowerSymmetricProfile, meanSymmetricProfile, upperSymmetricProfile]
  refine ⟨min_le_left _ _, le_max_left _ _, ?_, ?_⟩
  · linarith [min_le_left (S i j) (S j i), min_le_right (S i j) (S j i)]
  · linarith [le_max_left (S i j) (S j i), le_max_right (S i j) (S j i)]

theorem symmetricProfiles_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) :
    (∀ i j, 0 ≤ lowerSymmetricProfile S i j) ∧
      (∀ i j, 0 ≤ meanSymmetricProfile S i j) ∧
      (∀ i j, 0 ≤ upperSymmetricProfile S i j) := by
  refine ⟨fun i j => le_min (hS i j) (hS j i), fun i j => ?_, fun i j => (hS i j).trans (le_max_left _ _)⟩
  exact div_nonneg (add_nonneg (hS i j) (hS j i)) (by norm_num)

theorem meanSymmetricProfile_row_bound (S : Profile ι) {M : ℝ}
    (hRows : ∀ i, (∑ j, S i j) ≤ M) (hCols : ∀ j, (∑ i, S i j) ≤ M) (i : ι) :
    (∑ j, meanSymmetricProfile S i j) ≤ M := by
  simp only [meanSymmetricProfile, ← Finset.sum_div, Finset.sum_add_distrib]
  linarith [hRows i, hCols i]

theorem upperSymmetricProfile_row_bound {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) {M : ℝ}
    (hRows : ∀ i, (∑ j, S i j) ≤ M) (hCols : ∀ j, (∑ i, S i j) ≤ M) (i : ι) :
    (∑ j, upperSymmetricProfile S i j) ≤ 2 * M := by
  have hh : (∑ j, upperSymmetricProfile S i j) ≤ ∑ j, (S i j + S j i) :=
    Finset.sum_le_sum (fun j _ => max_le_add_of_nonneg (hS i j) (hS j i))
  rw [Finset.sum_add_distrib] at hh
  linarith [hRows i, hCols i]

theorem symmetricProfiles_entry_cap {S : Profile ι} {ε : ℝ} (hε : ∀ i j, S i j ≤ ε) :
    (∀ i j, lowerSymmetricProfile S i j ≤ ε) ∧
      (∀ i j, meanSymmetricProfile S i j ≤ ε) ∧
      (∀ i j, upperSymmetricProfile S i j ≤ ε) := by
  refine ⟨fun i j => (min_le_left _ _).trans (hε i j), fun i j => ?_, fun i j => max_le (hε i j) (hε j i)⟩
  dsimp [meanSymmetricProfile]
  linarith [hε i j, hε j i]

theorem symmetricProfiles_pointwise_gap (S : Profile ι) (i j : ι) :
    meanSymmetricProfile S i j - lowerSymmetricProfile S i j = |S i j - S j i| / 2 ∧
      upperSymmetricProfile S i j - meanSymmetricProfile S i j = |S i j - S j i| / 2 := by
  dsimp [meanSymmetricProfile, lowerSymmetricProfile, upperSymmetricProfile]
  rcases le_total (S i j) (S j i) with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

def normalizedAsymmetry (S : Profile ι) : ℝ :=
  (∑ i, ∑ j, |S i j - S j i|) / Fintype.card ι

def AsymptoticallySymmetric (S : GeneralProfileSequence) : Prop :=
  Filter.Tendsto (fun n => normalizedAsymmetry (S.S n)) Filter.atTop (nhds 0)

end EllipticLaw.Section5
