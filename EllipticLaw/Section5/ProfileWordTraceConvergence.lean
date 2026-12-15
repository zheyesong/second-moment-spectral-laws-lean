module

public import EllipticLaw.Section5.ProfileWordTreeMoments

/-! # Normalized actual Fock word traces converge under the marked-tree hypothesis -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem markedPlaneWeight_list_sum (S : Profile ι) (a : ι → ℂ)
    (ts : List MarkedPlaneTree) :
    (ts.map (fun t => markedPlaneWeight t S a)).sum =
      (∑ i, (ts.map (fun t => markedPlaneMessage t S a i)).sum) / (Fintype.card ι : ℂ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div]
    rw [← ih]
    rfl

theorem profileWordTreeValue_eq_average (S : Profile ι) (a : ι → ℂ)
    (W : List ProfileStarLetter) :
    profileWordTreeValue S a W =
      (∑ i, profileWordTreeMessage S a W i) / (Fintype.card ι : ℂ) :=
  markedPlaneWeight_list_sum S a (profileWordTreeExpansion W)

def profileWordVacuumMoment (S : Profile ι) (a : ι → ℂ)
    (W : List ProfileStarLetter) : ℂ :=
  Matrix.trace (fockMatrixExpectation (matrixWordProduct (profileStarWordOperator S a) W)) /
    (Fintype.card ι : ℂ)

theorem profileWordVacuumMoment_eq_treeValue (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ)
    (W : List ProfileStarLetter) :
    profileWordVacuumMoment S a W = profileWordTreeValue S a W := by
  rw [profileWordVacuumMoment, profileStarWord_expectation_eq_treeMessage S hS hSym,
    Matrix.trace_diagonal, profileWordTreeValue_eq_average]

theorem meanSymmetricProfile_eq_of_symmetric (S : Profile ι)
    (hSym : ∀ i j, S i j = S j i) : meanSymmetricProfile S = S := by
  funext i j
  simp only [meanSymmetricProfile]
  rw [← hSym i j]
  ring

theorem profileWordVacuumMoment_converges (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (hSym : ∀ n i j, S.S n i j = S.S n j i) (W : List ProfileStarLetter) :
    ∃ c : ℂ, Tendsto (fun n => profileWordVacuumMoment (S.S n) (a n) W)
      atTop (nhds c) := by
  obtain ⟨c, hc⟩ := profileWordTreeValue_converges S a hMarked W
  refine ⟨c, hc.congr' (Eventually.of_forall (fun n => ?_))⟩
  change profileWordTreeValue (meanSymmetricProfile (S.S n)) (a n) W =
    profileWordVacuumMoment (S.S n) (a n) W
  rw [meanSymmetricProfile_eq_of_symmetric _ (hSym n),
    profileWordVacuumMoment_eq_treeValue _ (S.nonneg n) (hSym n)]

end EllipticLaw.Section5
