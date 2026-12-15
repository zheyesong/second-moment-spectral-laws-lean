module

public import EllipticLaw.Appendix.SecondMomentExpansion
public import EllipticLaw.Appendix.MatchingInvolutions

/-!
# Appendix A.1: the mean transpositions

Centering eliminates every permutation containing a cycle of length at least
three from the first moment. The surviving involutions are the matchings.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

variable {n : ℕ}
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def permutationMean (P : PairLaw) (S : Profile ι) (z : ℂ)
    (σ : Equiv.Perm ι) : ℂ :=
  (∏ i, if σ i = i then z else 1) *
    ∏ e : OrderedEdge ι,
      if σ e.1.2 = e.1.1 then
        (if σ e.1.1 = e.1.2 then (S e.1.1 e.1.2 : ℂ) * P.tau else 0)
      else (if σ e.1.1 = e.1.2 then 0 else 1)

theorem permutationTensor_integrable (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (z : ℂ) (σ : Equiv.Perm (Fin n)) :
    Integrable (permutationTensor P D S z σ) (sampleMeasure P D n) := by
  unfold permutationTensor sampleMeasure
  have hi : Integrable (fun x : Fin n → Coordinates D.dim =>
      ∏ i, diagonalFactor D (S i i) z (decide (σ i = i)) (x i))
      (Measure.pi (fun _ => D.law)) :=
    Integrable.fintype_prod_dep (fun i =>
      (diagonalFactor_memLp D (S i i) z _).integrable (by norm_num))
  have he : Integrable (fun x : UpperEdge n → Coordinates P.dim =>
      ∏ e, pairFactor P (S e.1.1 e.1.2)
        (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2)) (x e))
      (Measure.pi (fun _ => P.law)) :=
    Integrable.fintype_prod_dep (fun e =>
      (pairFactor_memLp P (S e.1.1 e.1.2) _ _).integrable (by norm_num))
  exact hi.mul_prod he

theorem permutationTensor_integral (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ)
    (σ : Equiv.Perm (Fin n)) :
    (∫ ω, permutationTensor P D S z σ ω ∂sampleMeasure P D n) =
      permutationMean P S z σ := by
  unfold permutationTensor sampleMeasure
  have hi := integral_fintype_prod_eq_prod
    (fun i : Fin n => diagonalFactor D (S i i) z (decide (σ i = i)))
    (μ := fun _ => D.law)
  have he := integral_fintype_prod_eq_prod
    (fun e : UpperEdge n => pairFactor P (S e.1.1 e.1.2)
      (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2)))
    (μ := fun _ => P.law)
  have hp := integral_prod_mul
    (μ := Measure.pi (fun _ : Fin n => D.law))
    (ν := Measure.pi (fun _ : UpperEdge n => P.law))
    (fun x : Fin n → Coordinates D.dim =>
      ∏ i, diagonalFactor D (S i i) z (decide (σ i = i)) (x i))
    (fun x : UpperEdge n → Coordinates P.dim =>
      ∏ e, pairFactor P (S e.1.1 e.1.2)
        (decide (σ e.1.2 = e.1.1)) (decide (σ e.1.1 = e.1.2)) (x e))
  rw [hp, hi, he]
  unfold permutationMean
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : σ i = i <;> simp [diagonalFactor_integral, h]
  · apply Finset.prod_congr rfl
    intro e _
    rw [pairFactor_integral P (hS _ _)]
    by_cases hu : σ e.1.2 = e.1.1 <;> by_cases hl : σ e.1.1 = e.1.2 <;> simp [hu, hl]

/-- A permutation with a cycle longer than two has an unpaired centered edge. -/
theorem permutationMean_eq_zero_of_not_involutive (P : PairLaw)
    (S : Profile ι) (z : ℂ) (σ : Equiv.Perm ι)
    (hσ : ¬Function.Involutive σ) : permutationMean P S z σ = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, σ (σ i) ≠ i := by simpa only [Function.Involutive, not_forall] using hσ
  have hne : σ i ≠ i := by intro h; exact hi (by rw [h, h])
  unfold permutationMean
  suffices (∏ e : OrderedEdge ι,
      if σ e.1.2 = e.1.1 then
        (if σ e.1.1 = e.1.2 then (S e.1.1 e.1.2 : ℂ) * P.tau else 0)
      else (if σ e.1.1 = e.1.2 then 0 else 1)) = 0 by rw [this, mul_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply Finset.prod_eq_zero (Finset.mem_univ (⟨(σ i, i), hlt⟩ : OrderedEdge ι))
    simp [hi]
  · apply Finset.prod_eq_zero (Finset.mem_univ (⟨(i, σ i), hgt⟩ : OrderedEdge ι))
    simp [hi]

/-- In an involution both directions of an edge are selected together. -/
theorem permutationMean_of_involutive (P : PairLaw) (S : Profile ι) (z : ℂ)
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ) :
    permutationMean P S z σ =
      (∏ i, if σ i = i then z else 1) *
        ∏ e : OrderedEdge ι, if σ e.1.1 = e.1.2 then (S e.1.1 e.1.2 : ℂ) * P.tau else 1 := by
  unfold permutationMean
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  have hiff : σ e.1.2 = e.1.1 ↔ σ e.1.1 = e.1.2 := by
    constructor
    · intro h
      rw [← h]
      exact hσ e.1.2
    · intro h
      rw [← h]
      exact hσ e.1.1
  by_cases hu : σ e.1.2 = e.1.1
  · simp [hu, hiff.mp hu]
  · have hl : σ e.1.1 ≠ e.1.2 := fun h => hu (hiff.mpr h)
    simp [hu, hl]

theorem prod_fixed_points_constant (σ : Equiv.Perm ι) (z : ℂ) :
    (∏ i, if σ i = i then z else 1) = z ^ Fintype.card (Function.fixedPoints σ) := by
  classical
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  exact (Fintype.card_of_finset' (Finset.univ.filter (fun i => σ i = i))
    (by intro i; simp [Function.IsFixedPt])).symm

theorem prod_upperEdge_matching {M : Finset (ι × ι)}
    (hM : IsMatching Finset.univ M) (f : ι × ι → ℂ) :
    (∏ e : OrderedEdge ι, if e.1 ∈ M then f e.1 else 1) = ∏ e ∈ M, f e := by
  classical
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun e _ => e.1)
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he e' he' h
    exact Subtype.ext h
  · intro e he
    refine ⟨⟨e, (hM.1 e he).2.2⟩, ?_, rfl⟩
    simp [he]
  · intro e he
    rfl

theorem permutationMean_matchingEquiv (P : PairLaw) (S : Profile ι) (z : ℂ)
    {M : Finset (ι × ι)} (hM : IsMatching Finset.univ M) :
    permutationMean P S z (matchingEquiv M hM) =
      z ^ (Fintype.card ι - 2 * M.card) * ∏ e ∈ M, (S e.1 e.2 : ℂ) * P.tau := by
  rw [permutationMean_of_involutive P S z _ (matchingPartner_involutive hM),
    prod_fixed_points_constant, matchingEquiv_fixedPoints_card hM]
  have hcond (e : OrderedEdge ι) : matchingEquiv M hM e.1.1 = e.1.2 ↔ e.1 ∈ M := by
    calc
      _ ↔ e.1 ∈ involutionEdges (matchingEquiv M hM) := by
        change _ ↔ e.1 ∈ Finset.univ.filter (fun f : ι × ι =>
          f.1 < f.2 ∧ matchingEquiv M hM f.1 = f.2)
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, e.property]
      _ ↔ _ := by rw [involutionEdges_matchingEquiv hM]
  have hp : (∏ e : OrderedEdge ι, if matchingEquiv M hM e.1.1 = e.1.2 then
      (S e.1.1 e.1.2 : ℂ) * P.tau else 1) =
      ∏ e ∈ M, (S e.1 e.2 : ℂ) * P.tau := by
    simp_rw [hcond]
    exact prod_upperEdge_matching hM (fun e : ι × ι => (S e.1 e.2 : ℂ) * P.tau)
  rw [hp]

theorem signed_matching_mean (P : PairLaw) (S : Profile ι) (z : ℂ)
    {M : Finset (ι × ι)} (hM : IsMatching Finset.univ M) :
    (((Equiv.Perm.sign (matchingEquiv M hM) : ℤ) : ℂ) *
      permutationMean P S z (matchingEquiv M hM)) =
      ((-P.tau) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * z ^ (Fintype.card ι - 2 * M.card) := by
  have hsign : (((Equiv.Perm.sign (matchingEquiv M hM) : ℤ) : ℂ)) = (-1 : ℂ) ^ M.card := by
    rw [matchingEquiv_sign hM]
    norm_num
  have hpow : (-P.tau) ^ M.card = (-1 : ℂ) ^ M.card * P.tau ^ M.card := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hsign, permutationMean_matchingEquiv P S z hM,
    Finset.prod_mul_distrib, Finset.prod_const]
  rw [hpow]
  ring

/-- Reindexing the surviving signed first-moment terms by actual matchings. -/
theorem involution_sum_eq_matchingPolynomial (P : PairLaw) (S : Profile ι) (z : ℂ) :
    (∑ σ : {σ : Equiv.Perm ι // Function.Involutive σ},
      (((Equiv.Perm.sign σ.1 : ℤ) : ℂ) * permutationMean P S z σ.1)) =
      (matchingPolynomial S P.tau Finset.univ).eval z := by
  classical
  have heval : (matchingPolynomial S P.tau Finset.univ).eval z =
      ∑ M ∈ matchings (Finset.univ : Finset ι),
        ((-P.tau) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * z ^ (Fintype.card ι - 2 * M.card) := by
    simp only [matchingPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.card_univ]
  calc
    _ = ∑ M : {M : Finset (ι × ι) // M ∈ matchings Finset.univ},
        (((Equiv.Perm.sign (matchingEquiv M.1 ((mem_matchings_iff _ _).mp M.property)) : ℤ) : ℂ) *
          permutationMean P S z (matchingEquiv M.1 ((mem_matchings_iff _ _).mp M.property))) := by
      symm
      exact (matchingInvolutionEquiv (ι := ι)).sum_comp
        (fun σ => (((Equiv.Perm.sign σ.1 : ℤ) : ℂ) * permutationMean P S z σ.1))
    _ = ∑ M : {M : Finset (ι × ι) // M ∈ matchings Finset.univ},
        ((-P.tau) ^ M.1.card * ∏ e ∈ M.1, (S e.1 e.2 : ℂ)) * z ^ (Fintype.card ι - 2 * M.1.card) := by
      apply Finset.sum_congr rfl
      intro M _
      exact signed_matching_mean P S z ((mem_matchings_iff _ _).mp M.property)
    _ = ∑ M ∈ matchings (Finset.univ : Finset ι),
        ((-P.tau) ^ M.card * ∏ e ∈ M, (S e.1 e.2 : ℂ)) * z ^ (Fintype.card ι - 2 * M.card) := by
      symm
      exact Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = _ := heval.symm

theorem determinant_integrable (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hsym : ∀ i j, S i j = S j i) (z : ℂ) :
    Integrable (fun ω => characteristicDeterminant (reciprocalMatrix P D S ω) z)
      (sampleMeasure P D n) := by
  apply (integrable_finsetSum Finset.univ (fun σ _ =>
    (permutationTensor_integrable P D S z σ).const_mul
      (((Equiv.Perm.sign σ : ℤ) : ℂ)))).congr
  filter_upwards [] with ω
  rw [determinant_eq_tensor_sum P D S hsym]

/-- The exact mean determinant equals the weighted matching polynomial. This is
the mean-transposition collection used throughout Appendix A.1. -/
theorem determinant_mean_eq_matchingPolynomial (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    (∫ ω, characteristicDeterminant (reciprocalMatrix P D S ω) z ∂sampleMeasure P D n) =
      (matchingPolynomial S P.tau Finset.univ).eval z := by
  classical
  have hfilter :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Function.Involutive σ),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * permutationMean P S z σ)) =
      ∑ σ : Equiv.Perm (Fin n), (((Equiv.Perm.sign σ : ℤ) : ℂ) * permutationMean P S z σ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro σ _ hnot
    have hn : ¬Function.Involutive σ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnot
    rw [permutationMean_eq_zero_of_not_involutive P S z σ hn, mul_zero]
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∫ ω, permutationTensor P D S z σ ω ∂sampleMeasure P D n) := by
      simp_rw [determinant_eq_tensor_sum P D S hsym]
      rw [integral_finsetSum _ (fun σ _ =>
        (permutationTensor_integrable P D S z σ).const_mul _)]
      apply Finset.sum_congr rfl
      intro σ _
      exact integral_const_mul _ _
    _ = ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * permutationMean P S z σ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [permutationTensor_integral P D S hS]
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Function.Involutive σ),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * permutationMean P S z σ := hfilter.symm
    _ = ∑ σ : {σ : Equiv.Perm (Fin n) // Function.Involutive σ},
        ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) * permutationMean P S z σ.1 := by
      exact Finset.sum_subtype _ (by simp) _
    _ = _ := involution_sum_eq_matchingPolynomial P S z

/-- The full matching-complement term is a lower bound for the actual second
moment as well as for the formal Gaussian partition. -/
theorem matching_mean_sq_le_secondMoment (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    (z : ℂ) :
    ‖(matchingPolynomial S P.tau Finset.univ).eval z‖ ^ 2 ≤
      secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z := by
  have hi := determinant_integrable P D S hsym z
  have h2 := determinant_square_integrable P D S hsym z
  have hL2 := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr h2
  have hv := complex_variance_identity hL2
  have hn : 0 ≤ ∫ ω,
      ‖characteristicDeterminant (reciprocalMatrix P D S ω) z -
        ∫ ω', characteristicDeterminant (reciprocalMatrix P D S ω') z
          ∂sampleMeasure P D n‖ ^ 2 ∂sampleMeasure P D n :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [hv, determinant_mean_eq_matchingPolynomial P D S hS hsym] at hn
  exact sub_nonneg.mp hn

theorem secondMoment_pos_of_matching_ne_zero (P : PairLaw) (D : DiagonalLaw)
    (S : Profile (Fin n)) (hS : ∀ i j, 0 ≤ S i j) (hsym : ∀ i j, S i j = S j i)
    {z : ℂ} (hz : (matchingPolynomial S P.tau Finset.univ).eval z ≠ 0) :
    0 < secondMoment (sampleMeasure P D n) (reciprocalMatrix P D S) z :=
  (sq_pos_of_pos (norm_pos_iff.mpr hz)).trans_le
    (matching_mean_sq_le_secondMoment P D S hS hsym z)

end EllipticLaw
