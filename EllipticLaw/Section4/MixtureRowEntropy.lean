module

public import EllipticLaw.Section4.PermutationRowEntropy
public import EllipticLaw.Section4.FiniteLawKernels

/-! # Averaged row relative entropy in a mixture with a prescribed permutation marginal -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R]

theorem mixture_edge_energy (ρ : FiniteLaw R) (K : R → FiniteLaw (Equiv.Perm ι))
    (P : FiniteLaw (Equiv.Perm ι)) (hP : ρ.bind K = P) (A : Profile ι) :
    (∑ r, ρ.mass r * ∑ i, ∑ j, edgeMarginal (K r) i j * Real.log (A i j)) =
      ∑ i, ∑ j, edgeMarginal P i j * Real.log (A i j) := by
  have hh := ρ.bind_expect K (fun σ => ∑ i, Real.log (A i (σ i)))
  rw [hP] at hh
  have he (Q : FiniteLaw (Equiv.Perm ι)) :=
    permutation_mean_edge_energy Q (fun i j => Real.log (A i j))
  simp_rw [he] at hh
  exact hh.symm

theorem mixture_rowRelativeEntropy_upper (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i)
    (ρ : FiniteLaw R) (K : R → FiniteLaw (Equiv.Perm ι)) (P : FiniteLaw (Equiv.Perm ι))
    (hP : ρ.bind K = P) (hsupport : ∀ r i j, A i j = 0 → edgeMarginal (K r) i j = 0) :
    (∑ r, ρ.mass r * rowRelativeEntropySum A hA hrow (K r)) ≤
      (∑ i, Real.log (rowVarianceSum A i)) -
        (∑ i, ∑ j, edgeMarginal P i j * Real.log (A i j)) - ∑ r, ρ.mass r * (K r).entropy := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    mul_le_mul_of_nonneg_left (rowRelativeEntropySum_upper A hA hrow (K r) (hsupport r)) (ρ.nonneg r))
  simp_rw [mul_sub] at hh
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ρ.total, one_mul] at hh
  rw [mixture_edge_energy ρ K P hP A] at hh
  exact hh

theorem gibbs_mixture_rowRelativeEntropy_upper (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (hZ : 0 < Matrix.permanent A)
    (ρ : FiniteLaw R) (K : R → FiniteLaw (Equiv.Perm ι))
    (hP : ρ.bind K = permutationGibbsLaw A hA hZ)
    (hsupport : ∀ r i j, A i j = 0 → edgeMarginal (K r) i j = 0)
    {C : ℝ} (hcost : (permutationGibbsLaw A hA hZ).entropy - ∑ r, ρ.mass r * (K r).entropy ≤ C) :
    (∑ r, ρ.mass r * rowRelativeEntropySum A hA hrow (K r)) ≤
      (∑ i, Real.log (rowVarianceSum A i)) - Real.log (Matrix.permanent A) + C := by
  have hh := mixture_rowRelativeEntropy_upper A hA hrow ρ K _ hP hsupport
  have he := log_permanent_eq_edge_energy_add_entropy A hA hZ
  linarith

end EllipticLaw.Section4
