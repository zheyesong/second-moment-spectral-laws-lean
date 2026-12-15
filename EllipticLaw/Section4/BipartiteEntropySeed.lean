module

public import EllipticLaw.Section4.BipartiteMatchingSystem
public import EllipticLaw.Section4.SupportedRowCapacity
public import EllipticLaw.Appendix.PermanentEntropy

/-! # The initial entropy bound and its value after all contractions -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι]

def pairedEntropySeed (A Q : Profile ι) : ℝ :=
  ∑ i, ∑ j, (Q i j * Real.log (A i j / Q i j) + Q i j * Real.log (1 / Q i j))

theorem pairedEntropySeed_sub_binary (A Q : Profile ι) :
    pairedEntropySeed A Q - (∑ e : ι × ι, binaryEntropy (Q e.1 e.2)) =
      permanentEntropyFunctional A Q := by
  rw [Fintype.sum_prod_type]
  unfold pairedEntropySeed permanentEntropyFunctional
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [permanentEntropyEntry, binaryEntropy, one_div, Real.log_inv]
  ring

theorem bipartite_entropy_seed_capacity (A Q : Profile ι)
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hSupport : ∀ i j, A i j = 0 → Q i j = 0)
    (hRow : ∀ i, ∑ j, Q i j = 1) (hCol : ∀ j, ∑ i, Q i j = 1)
    (y z : ι × ι → ℝ) (hy : ∀ e, 0 < y e) (hz : ∀ e, 0 < z e) :
    Real.exp (pairedEntropySeed A Q + ∑ e : ι × ι,
      Q e.1 e.2 * (Real.log (y e) + Real.log (z e))) ≤
        (∏ i, ∑ j, A i j * y (i,j)) * (∏ j, ∑ i, z (i,j)) := by
  classical
  have hR := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => (Real.exp_pos _).le)
    (fun i _ => supported_row_entropy_capacity (A i) (Q i) (fun j => y (i,j))
      (hA i) (hQ i) (hSupport i) (hRow i) (fun j => hy (i,j)))
  have hC := Finset.prod_le_prod₀
    (fun j (_ : j ∈ (Finset.univ : Finset ι)) => (Real.exp_pos _).le)
    (fun j _ => supported_row_entropy_capacity (fun _ => 1) (fun i => Q i j) (fun i => z (i,j))
      (by simp) (fun i => hQ i j) (by simp) (hCol j) (fun i => hz (i,j)))
  simp only [one_mul] at hC
  have h := mul_le_mul hR hC
    (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    (Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hy (i,j)).le)))
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add] at h
  convert h using 1
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib, mul_add, Prod.fst, Prod.snd]
  rw [Finset.sum_comm (f := fun j i => Q i j * Real.log (1 / Q i j)),
    Finset.sum_comm (f := fun j i => Q i j * Real.log (z (i,j)))]
  unfold pairedEntropySeed
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The complete contraction argument, before the final perfect-matching/permanent
identification. All nonnegative supported doubly stochastic trials are included. -/
theorem permanentEntropy_le_bipartite_partition [LinearOrder ι] (A Q : Profile ι)
    (hA : ∀ i j, 0 ≤ A i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hSupport : ∀ i j, A i j = 0 → Q i j = 0)
    (hRow : ∀ i, ∑ j, Q i j = 1) (hCol : ∀ j, ∑ i, Q i j = 1) :
    Real.exp (permanentEntropyFunctional A Q) ≤
      monomerMatchingPartition (bipartiteProfile A) (fun _ => 0) Finset.univ := by
  have hQ1 (i j : ι) : Q i j ≤ 1 := by
    calc
      _ ≤ ∑ k, Q i k := Finset.single_le_sum (fun k _ => hQ i k) (Finset.mem_univ j)
      _ = 1 := hRow i
  have h := matching_entropy_contractions
    (fun e : ι × ι => bipartiteLeft e.1) (fun e => bipartiteRight e.2)
    (fun e => A e.1 e.2) (fun e => Q e.1 e.2) (fun _ => 0) (by simp)
    Finset.univ bipartiteColor Finset.univ (fun _ _ => 0) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [bipartiteColor, bipartiteLeft, bipartiteRight])
    (fun e _ => hA e.1 e.2) (fun e _ => hQ e.1 e.2) (fun e _ => hQ1 e.1 e.2)
    (pairedEntropySeed A Q) (by
      intro y hy z hz
      rw [bipartite_initial_partition]
      exact bipartite_entropy_seed_capacity A Q hA hQ hSupport hRow hCol y z hy hz)
  rwa [pairedEntropySeed_sub_binary, bipartite_edge_system_profile] at h

end EllipticLaw.Section4
