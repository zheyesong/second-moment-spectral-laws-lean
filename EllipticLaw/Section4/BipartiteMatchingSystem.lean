module

public import EllipticLaw.Section4.MatchingEntropyContractions
public import Mathlib.Order.Sum.Order

/-! # The bipartite edge system associated to a square matrix -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev BipartiteVertex (ι : Type*) := ι ⊕ₗ ι

def bipartiteLeft {ι : Type*} (i : ι) : BipartiteVertex ι := toLex (Sum.inl i)
def bipartiteRight {ι : Type*} (j : ι) : BipartiteVertex ι := toLex (Sum.inr j)

def bipartiteColor {ι : Type*} (u : BipartiteVertex ι) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) (ofLex u)

def bipartiteProfile {ι : Type*} (A : Profile ι) : Profile (BipartiteVertex ι) :=
  fun u v => match ofLex u, ofLex v with
    | Sum.inl i, Sum.inr j => A i j
    | Sum.inr j, Sum.inl i => A i j
    | _, _ => 0

theorem bipartiteProfile_symmetric {ι : Type*} (A : Profile ι) :
    ∀ u v, bipartiteProfile A u v = bipartiteProfile A v u := by
  intro u v
  cases u <;> cases v <;> rfl

theorem bipartiteProfile_nonneg {ι : Type*} (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ u v, 0 ≤ bipartiteProfile A u v := by
  intro u v
  induction u using Lex.rec
  induction v using Lex.rec
  rename_i u v
  cases u <;> cases v <;> simp [bipartiteProfile, hA]

theorem bipartiteProfile_same_color {ι : Type*} (A : Profile ι) :
    ∀ u v, bipartiteColor u = bipartiteColor v → bipartiteProfile A u v = 0 := by
  intro u v
  induction u using Lex.rec
  induction v using Lex.rec
  rename_i u v
  cases u <;> cases v <;> simp [bipartiteProfile, bipartiteColor]

theorem bipartiteProfile_left_right {ι : Type*} (A : Profile ι) (i j : ι) :
    bipartiteProfile A (bipartiteLeft i) (bipartiteRight j) = A i j := rfl

theorem bipartite_edge_system_profile {ι : Type*} [Fintype ι] [LinearOrder ι] (A : Profile ι) :
    edgeSystemProfile (fun _ _ => 0) (fun e : ι × ι => bipartiteLeft e.1)
      (fun e => bipartiteRight e.2) (fun e => A e.1 e.2) Finset.univ = bipartiteProfile A := by
  ext u v
  induction u using Lex.rec
  induction v using Lex.rec
  rename_i u v
  cases u <;> cases v <;>
    simp [edgeSystemProfile, Fintype.sum_prod_type, bipartiteLeft, bipartiteRight, bipartiteProfile, ite_and, eq_comm]

theorem bipartite_edge_system_monomer_left {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Profile ι) (y z : ι × ι → ℝ) (i : ι) :
    edgeSystemMonomer (fun _ => 0) (fun e : ι × ι => bipartiteLeft e.1)
      (fun e => bipartiteRight e.2) (fun e => A e.1 e.2) y z Finset.univ (bipartiteLeft i) =
        ∑ j, A i j * y (i,j) := by
  simp [edgeSystemMonomer, Fintype.sum_prod_type, bipartiteLeft, bipartiteRight]

theorem bipartite_edge_system_monomer_right {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Profile ι) (y z : ι × ι → ℝ) (j : ι) :
    edgeSystemMonomer (fun _ => 0) (fun e : ι × ι => bipartiteLeft e.1)
      (fun e => bipartiteRight e.2) (fun e => A e.1 e.2) y z Finset.univ (bipartiteRight j) =
        ∑ i, z (i,j) := by
  simp [edgeSystemMonomer, Fintype.sum_prod_type, bipartiteLeft, bipartiteRight]

theorem zeroProfile_monomer_partition {ι : Type*} [LinearOrder ι]
    (m : ι → ℝ) (J : Finset ι) :
    monomerMatchingPartition (fun _ _ => 0) m J = ∏ u ∈ J, m u := by
  unfold monomerMatchingPartition
  rw [Finset.sum_eq_single ∅]
  · exact monomerMatchingWeight_empty _ m J
  · intro M _ hM
    have hNE : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM
    obtain ⟨e, he⟩ := hNE
    unfold monomerMatchingWeight
    rw [Finset.prod_eq_zero he (by rfl), zero_mul]
  · simp [mem_matchings_iff, IsMatching]

theorem bipartite_initial_partition {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Profile ι) (y z : ι × ι → ℝ) :
    monomerMatchingPartition (fun _ _ => 0)
      (edgeSystemMonomer (fun _ => 0) (fun e : ι × ι => bipartiteLeft e.1)
        (fun e => bipartiteRight e.2) (fun e => A e.1 e.2) y z Finset.univ) Finset.univ =
      (∏ i, ∑ j, A i j * y (i,j)) * (∏ j, ∑ i, z (i,j)) := by
  rw [zeroProfile_monomer_partition]
  change (∏ u : ι ⊕ ι, _) = _
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact bipartite_edge_system_monomer_left A y z i
  · apply Finset.prod_congr rfl
    intro j _
    exact bipartite_edge_system_monomer_right A y z j

end EllipticLaw.Section4
