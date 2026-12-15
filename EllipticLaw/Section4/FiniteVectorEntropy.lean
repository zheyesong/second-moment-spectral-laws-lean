module

public import EllipticLaw.Section4.ConditionalVariableEntropy

/-! # Subadditivity for finitely many coordinates, also under conditioning -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

def partialObservation [DecidableEq ι] (I : Finset ι) (v : ι → β) : ι → Option β :=
  fun i => if i ∈ I then some (v i) else none

theorem partialObservation_insert [DecidableEq ι] (I : Finset ι) (i : ι) (v : ι → β) :
    partialObservation (insert i I) v = Function.update (partialObservation I v) i (some (v i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [partialObservation]
  · simp [partialObservation, hj]

theorem FiniteLaw.entropy_partialObservation_le [DecidableEq β] [DecidableEq ι]
    (P : FiniteLaw α) (f : α → ι → β) (I : Finset ι) :
    (P.map (fun a => partialObservation I (f a))).entropy ≤ ∑ i ∈ I, (P.map (fun a => f a i)).entropy := by
  induction I using Finset.induction_on with
  | empty =>
      have he : (fun a => partialObservation (∅ : Finset ι) (f a)) = (fun _ : α => fun _ : ι => (none : Option β)) := by
        funext a i
        simp [partialObservation]
      rw [he, P.map_const, FiniteLaw.entropy_dirac]
      simp
  | @insert i I hi hI =>
      let decode : β × (ι → Option β) → ι → Option β := fun p => Function.update p.2 i (some p.1)
      have he : (P.map (fun a => (f a i, partialObservation I (f a)))).map decode =
          P.map (fun a => partialObservation (insert i I) (f a)) := by
        rw [FiniteLaw.map_comp]
        congr 1
        funext a
        exact (partialObservation_insert I i (f a)).symm
      have hh := (P.map (fun a => (f a i, partialObservation I (f a)))).entropy_map_le decode
      rw [he] at hh
      calc
        _ ≤ (P.map (fun a => (f a i, partialObservation I (f a)))).entropy := hh
        _ ≤ (P.map (fun a => f a i)).entropy + (P.map (fun a => partialObservation I (f a))).entropy :=
          P.entropy_pair_le _ _
        _ ≤ (P.map (fun a => f a i)).entropy + ∑ j ∈ I, (P.map (fun a => f a j)).entropy := by
          linarith
        _ = _ := by rw [Finset.sum_insert hi]

theorem FiniteLaw.entropy_vector_le [DecidableEq β] [DecidableEq ι]
    (P : FiniteLaw α) (f : α → ι → β) :
    (P.map f).entropy ≤ ∑ i, (P.map (fun a => f a i)).entropy := by
  let e : (ι → β) → (ι → Option β) := fun v i => some (v i)
  have he : Function.Injective e := by
    intro v w hvw
    funext i
    exact Option.some.inj (congrFun hvw i)
  have hh := (P.map f).entropy_map_of_injective e he
  have hm : (P.map f).map e = P.map (fun a => partialObservation Finset.univ (f a)) := by
    rw [FiniteLaw.map_comp]
    congr 1
    funext a i
    simp [e, partialObservation]
  rw [hm] at hh
  rw [← hh]
  exact P.entropy_partialObservation_le f Finset.univ

theorem FiniteLaw.entropy_le_sum_coordinate_entropy [DecidableEq β] [DecidableEq ι]
    (P : FiniteLaw (ι → β)) : P.entropy ≤ ∑ i, (P.map (fun v => v i)).entropy := by
  have hh := P.entropy_vector_le id
  simpa only [FiniteLaw.map_id, id_eq] using hh

theorem FiniteLaw.conditionalVariableEntropy_vector_le [DecidableEq β] [DecidableEq γ] [DecidableEq ι]
    (P : FiniteLaw α) (f : α → ι → β) (r : α → γ) :
    P.conditionalVariableEntropy f r ≤ ∑ i, P.conditionalVariableEntropy (fun a => f a i) r := by
  unfold FiniteLaw.conditionalVariableEntropy
  calc
    _ ≤ ∑ c, (P.map r).mass c * ∑ i, ((P.condition r c).map (fun a => f a i)).entropy := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left ((P.condition r c).entropy_vector_le f) ((P.map r).nonneg c)
    _ = _ := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]

end EllipticLaw.Section4
