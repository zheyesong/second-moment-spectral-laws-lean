module

public import EllipticLaw.Section4.DysonLogMap

/-! # Constructing a positive Dyson solution at every positive height -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dysonLogMap_exists_fixedPoint (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    ∃ a ∈ dysonLogBoxSet ι η, dysonLogMap S q η a = a := by
  let F := dysonLogMap S q η
  let B := dysonLogBoxSet ι η
  let k : NNReal := ⟨dampedLogFactor η (dysonProfileMass S) (-Real.log η),
    dampedLogFactor_nonneg hη (dysonProfileMass_nonneg S hS)⟩
  have hF : Set.MapsTo F B B := fun a _ => dysonLogMap_mem S q hS hq hη a
  have hc : ContractingWith k (hF.restrict F B B) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    · exact dampedLogFactor_lt_one hη (dysonProfileMass_nonneg S hS)
    · exact dysonLogMap_dist_bound S q hS hq hη a.val b.val a.property b.property
  let a₀ : Bool × ι → ℝ := fun _ => -Real.log η
  have ha₀ : a₀ ∈ B := fun _ => le_rfl
  obtain ⟨a, ha, hf, _, _⟩ := ContractingWith.exists_fixedPoint'
    (dysonLogBoxSet_closed η).isComplete hF hc ha₀ (edist_ne_top a₀ (F a₀))
  exact ⟨a, ha, hf⟩

def positiveDysonSolutionOfLogFixedPoint (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η)
    (a : Bool × ι → ℝ) (ha : dysonLogMap S q η a = a) : PositiveDysonSolution S q η where
  u := fun i => Real.exp (a (false, i))
  v := fun i => Real.exp (a (true, i))
  u_pos := fun i => Real.exp_pos _
  v_pos := fun i => Real.exp_pos _
  u_eq := by
    intro i
    have hg : 0 < η + ∑ j, S i j * Real.exp (a (true, j)) :=
      add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (Real.exp_pos _).le))
    have hl : 0 < η + ∑ j, S j i * Real.exp (a (false, j)) :=
      add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (Real.exp_pos _).le))
    have hh := congrArg Real.exp (congrFun ha (false, i))
    change Real.exp (logReciprocalUpdate (q i)
      (Real.log (η + ∑ j, S i j * Real.exp (a (true, j))))
      (Real.log (η + ∑ j, S j i * Real.exp (a (false, j))))) = Real.exp (a (false, i)) at hh
    rw [exp_logReciprocalUpdate (hq i), Real.exp_log hg, Real.exp_log hl] at hh
    exact hh.symm
  v_eq := by
    intro i
    have hg : 0 < η + ∑ j, S i j * Real.exp (a (true, j)) :=
      add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS i j) (Real.exp_pos _).le))
    have hl : 0 < η + ∑ j, S j i * Real.exp (a (false, j)) :=
      add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hS j i) (Real.exp_pos _).le))
    have hh := congrArg Real.exp (congrFun ha (true, i))
    change Real.exp (logReciprocalUpdate (q i)
      (Real.log (η + ∑ j, S j i * Real.exp (a (false, j))))
      (Real.log (η + ∑ j, S i j * Real.exp (a (true, j))))) = Real.exp (a (true, i)) at hh
    rw [exp_logReciprocalUpdate (hq i), Real.exp_log hl, Real.exp_log hg] at hh
    simpa only [dysonG, dysonL, mul_comm] using hh.symm

theorem exists_positiveDysonSolution (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    Nonempty (PositiveDysonSolution S q η) := by
  obtain ⟨a, _, ha⟩ := dysonLogMap_exists_fixedPoint S q hS hq hη
  exact ⟨positiveDysonSolutionOfLogFixedPoint S q hS hq hη a ha⟩

def canonicalPositiveDysonSolution (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    PositiveDysonSolution S q η := Classical.choice (exists_positiveDysonSolution S q hS hq hη)

end EllipticLaw.Section4
