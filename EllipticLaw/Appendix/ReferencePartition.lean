module

public import EllipticLaw.Appendix.ReferenceOrthogonality
public import EllipticLaw.Appendix.PermutationActivity
public import EllipticLaw.Appendix.ActiveConfiguration

/-!
# Appendix A.1: the reference matching-permanent partition

Any reciprocal pair law with `kappa = 0` and `gamma = 1` has exactly the
matching-permanent second moment in (3.2). No Gaussian moment formula is
assumed in this finite identity.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {n : ℕ}

theorem activeSupportWeight_eq_activity_sum (P : PairLaw) (D : DiagonalLaw)
    (hκ : P.kappa = 0) (hγ : P.gamma = 1)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (B : Finset (MatrixBlockIndex n)) :
    activeSupportWeight P D S B =
      ∑ ρ : ActiveCyclePermutation B, ∏ i : ActiveVertices B, S (ρ.1 i) i := by
  apply Complex.ofReal_injective
  rw [activeSupportWeight_eq_diagonal_kernel_sum P D hκ S hS B, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [ρ.property.activeGramKernel_diagonal P hγ S hsym, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Equiv.Perm.subtypeCongr.left_apply_subtype]

/-- The active coefficient is the permanent on the induced vertex set. -/
theorem activeVertexWeight_eq_permanentOn (P : PairLaw) (D : DiagonalLaw)
    (hκ : P.kappa = 0) (hγ : P.gamma = 1)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (I : Finset (Fin n)) : activeVertexWeight P D S I = permanentOn S I := by
  classical
  unfold activeVertexWeight
  simp_rw [activeSupportWeight_eq_activity_sum P D hκ hγ S hS hsym]
  rw [← sum_activeConfiguration I
    (fun B ρ => ∏ i : ActiveVertices B, S (ρ.1 i) i)]
  calc
    _ = ∑ C : ActiveConfiguration I, ∏ i : {i // i ∈ I}, S (C.permutation i) i := by
      apply Finset.sum_congr rfl
      intro C _
      exact C.activity_eq S
    _ = ∑ ρ : Equiv.Perm {i // i ∈ I}, ∏ i : {i // i ∈ I}, S (ρ i) i :=
      (activeConfigurationEquiv I).sum_comp (fun ρ => ∏ i : {i // i ∈ I}, S (ρ i) i)
    _ = _ := rfl

/-- Exact reference identity (3.2), under the two reference moment values. -/
theorem secondMoment_eq_matchingPartition_of_reference_moments (P : PairLaw) (D : DiagonalLaw)
    (hκ : P.kappa = 0) (hγ : P.gamma = 1)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      matchingPartition S P.tau z := by
  classical
  rw [secondMoment_eq_matching_vertex_sum P D S hS hsym]
  simp_rw [activeVertexWeight_eq_permanentOn P D hκ hγ S hS hsym]
  unfold matchingPartition
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.compl_eq_univ_sdiff]
  exact mul_comm _ _

end EllipticLaw
