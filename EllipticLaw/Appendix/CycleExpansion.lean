module

public import EllipticLaw.Appendix.ReversalGramSum
public import EllipticLaw.Appendix.ActiveConfiguration

/-!
# Proposition A.1: the exact reciprocal-pair second-moment cycle expansion

The active coefficient is the permutation sum with multiplier
`gamma ^ C2 * product_c (1 + re (kappa ^ n+ * conj kappa ^ n-))`.
Permutations of an induced vertex set are extended by the identity only to
retain the ambient linear order in the ascent/descent counts. The added fixed
points have multiplier one.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {n : ℕ}

def activeCycleWeightedActivity (γ : ℝ) (κ : ℂ) (S : Profile (Fin n))
    (B : Finset (MatrixBlockIndex n)) (ρ : ActiveCyclePermutation B) : ℝ :=
  permutationCycleWeight γ κ (activeExtension ρ) * ∏ i : ActiveVertices B, S (ρ.1 i) i

theorem activeSupportWeight_eq_card_mul_chosen (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (B : Finset (MatrixBlockIndex n)) (ρ : ActiveCyclePermutation B) :
    activeSupportWeight P D S B = (Fintype.card (ActiveCyclePermutation B) : ℝ) *
      activeCycleWeightedActivity P.gamma P.kappa S B ρ := by
  apply Complex.ofReal_injective
  have hact : pureSupportKernel S B (activeExtension ρ) =
      ((∏ i : ActiveVertices B, S (ρ.1 i) i : ℝ) : ℂ) := by
    rw [ρ.property.pureSupportKernel_eq_activity S hsym, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Equiv.Perm.subtypeCongr.left_apply_subtype]
  have hcount := ρ.property.activeTranspositionCount_eq_cycleCount (activeExtension_outside ρ)
  have hcard : ((Fintype.card (ActiveCyclePermutation B) : ℝ) : ℂ) =
      (2 : ℂ) ^ (longCycleFactors (activeExtension ρ)).card := by
    rw [activeCyclePermutation_card ρ]
    norm_cast
  rw [activeSupportWeight_eq_chosen_cycle_product P D S hS B ρ,
    activeGramKernel_diagonal_extract_gamma, hact, hcount]
  simp only [activeCycleWeightedActivity, permutationCycleWeight,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
  rw [hcard]
  ring

theorem activeCycleWeightedActivity_constant (γ : ℝ) (κ : ℂ) (S : Profile (Fin n))
    (hsym : ∀ i j, S i j = S j i) (B : Finset (MatrixBlockIndex n))
    (ρ η : ActiveCyclePermutation B) :
    activeCycleWeightedActivity γ κ S B η = activeCycleWeightedActivity γ κ S B ρ := by
  obtain ⟨F, _, hF⟩ := ρ.property.exists_cycleReversal η.property
    (fun i hi => (activeExtension_outside η i hi).trans (activeExtension_outside ρ i hi).symm)
  have hw : permutationCycleWeight γ κ (activeExtension η) =
      permutationCycleWeight γ κ (activeExtension ρ) := by
    change cycleReversal (activeExtension ρ) F = activeExtension η at hF
    exact (congrArg (permutationCycleWeight γ κ) hF).symm.trans
      (permutationCycleWeight_cycleReversal γ κ (activeExtension ρ) F)
  have ha : (∏ i : ActiveVertices B, S (η.1 i) i) =
      ∏ i : ActiveVertices B, S (ρ.1 i) i := by
    apply Complex.ofReal_injective
    have h := η.property.pureSupportKernel_eq S ρ.property
    rw [η.property.pureSupportKernel_eq_activity S hsym,
      ρ.property.pureSupportKernel_eq_activity S hsym] at h
    simpa only [Complex.ofReal_prod, Equiv.Perm.subtypeCongr.left_apply_subtype] using h
  unfold activeCycleWeightedActivity
  rw [hw, ha]

/-- Exact evaluation of the active squared-norm coefficient. -/
theorem activeSupportWeight_eq_cycle_sum (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (B : Finset (MatrixBlockIndex n)) :
    activeSupportWeight P D S B =
      ∑ ρ : ActiveCyclePermutation B, activeCycleWeightedActivity P.gamma P.kappa S B ρ := by
  classical
  by_cases h : Nonempty (ActiveCyclePermutation B)
  · let ρ : ActiveCyclePermutation B := Classical.choice h
    rw [activeSupportWeight_eq_card_mul_chosen P D S hS hsym B ρ]
    simp only [activeCycleWeightedActivity_constant P.gamma P.kappa S hsym B ρ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · let : IsEmpty (ActiveCyclePermutation B) := not_nonempty_iff.mp h
    apply Complex.ofReal_injective
    rw [activeSupportWeight_eq_kernel_sum P D S hS B]
    simp

def cyclePartitionOn (S : Profile (Fin n)) (γ : ℝ) (κ : ℂ) (I : Finset (Fin n)) : ℝ :=
  ∑ π : Equiv.Perm {i // i ∈ I},
    permutationCycleWeight γ κ (π.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) *
      ∏ i : {i // i ∈ I}, S (π i) i

theorem ActiveConfiguration.weightedActivity_eq (γ : ℝ) (κ : ℂ) (S : Profile (Fin n))
    {I : Finset (Fin n)} (C : ActiveConfiguration I) :
    activeCycleWeightedActivity γ κ S C.1.1 C.1.2 =
      permutationCycleWeight γ κ (C.permutation.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) *
        ∏ i : {i // i ∈ I}, S (C.permutation i) i := by
  change permutationCycleWeight γ κ C.fullPermutation * _ = _
  rw [C.full_as_extension, C.activity_eq S]

theorem activeVertexWeight_eq_cyclePartitionOn (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (I : Finset (Fin n)) : activeVertexWeight P D S I = cyclePartitionOn S P.gamma P.kappa I := by
  classical
  unfold activeVertexWeight
  simp_rw [activeSupportWeight_eq_cycle_sum P D S hS hsym]
  rw [← sum_activeConfiguration I (activeCycleWeightedActivity P.gamma P.kappa S)]
  calc
    _ = ∑ C : ActiveConfiguration I,
        permutationCycleWeight P.gamma P.kappa
          (C.permutation.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) *
          ∏ i : {i // i ∈ I}, S (C.permutation i) i := by
      apply Finset.sum_congr rfl
      intro C _
      exact C.weightedActivity_eq P.gamma P.kappa S
    _ = _ := (activeConfigurationEquiv I).sum_comp
      (fun π => permutationCycleWeight P.gamma P.kappa
        (π.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})) * ∏ i : {i // i ∈ I}, S (π i) i)

/-- Proposition A.1: the exact second-moment identity for the actual
reciprocal-pair matrix law, valid in every dimension. -/
theorem secondMoment_cycle_expansion (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z =
      ∑ I : Finset (Fin n), ‖(matchingPolynomial S P.tau Iᶜ).eval z‖ ^ 2 *
        cyclePartitionOn S P.gamma P.kappa I := by
  rw [secondMoment_eq_matching_vertex_sum P D S hS hsym]
  simp_rw [activeVertexWeight_eq_cyclePartitionOn P D S hS hsym]

end EllipticLaw
