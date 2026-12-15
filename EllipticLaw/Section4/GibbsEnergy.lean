module

public import EllipticLaw.Section4.PermutationMarginals

/-! # Gibbs energy expressed through actual permutation edge marginals -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem permutation_mean_edge_energy (P : FiniteLaw (Equiv.Perm ι)) (E : Profile ι) :
    (∑ σ, P.mass σ * ∑ i, E i (σ i)) = ∑ i, ∑ j, edgeMarginal P i j * E i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  symm
  simp only [edgeMarginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem gibbs_mass_mul_logWeight (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) (σ : Equiv.Perm ι) :
    (permutationGibbsLaw A hA hZ).mass σ * Real.log (permutationWeight A σ) =
      (permutationGibbsLaw A hA hZ).mass σ * ∑ i, Real.log (A i (σ i)) := by
  by_cases hw : permutationWeight A σ = 0
  · simp only [permutationGibbsLaw_mass, hw, zero_div, zero_mul]
  · have he : ∀ i ∈ (Finset.univ : Finset ι), A i (σ i) ≠ 0 := by
      intro i hi hz
      exact hw (Finset.prod_eq_zero hi hz)
    rw [permutationWeight, Real.log_prod he]

theorem log_permanent_eq_edge_energy_add_entropy (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) :
    Real.log (Matrix.permanent A) =
      (∑ i, ∑ j, edgeMarginal (permutationGibbsLaw A hA hZ) i j * Real.log (A i j)) +
        (permutationGibbsLaw A hA hZ).entropy := by
  rw [log_permanent_eq_mean_logWeight_add_entropy A hA hZ]
  simp_rw [gibbs_mass_mul_logWeight]
  have hh := permutation_mean_edge_energy (permutationGibbsLaw A hA hZ)
    (fun i j => Real.log (A i j))
  exact congrArg (fun e => e + (permutationGibbsLaw A hA hZ).entropy) hh

end EllipticLaw.Section4
