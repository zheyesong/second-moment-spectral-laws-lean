module

public import EllipticLaw.Appendix.PermutationCycleWeights
public import EllipticLaw.Appendix.OrientationGramSum

/-!
# Appendix A.1: regrouping products by cycle factors

Selected cycle supports are disjoint. Products over their vertices therefore
factor into products over cycles, and each oriented covariance product is a
power of `kappa` times a power of its conjugate.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem product_selected_cycle_supports (σ : Equiv.Perm ι) (F : Finset (Equiv.Perm ι))
    (hF : F ⊆ σ.cycleFactorsFinset) (f : ι → ℂ) :
    (∏ i, if σ.cycleOf i ∈ F then f i else 1) = ∏ c ∈ F, ∏ i ∈ c.support, f i := by
  classical
  rw [← Finset.prod_filter]
  calc
    _ = ∏ p ∈ F.sigma (fun c => c.support), f p.2 := by
      apply Finset.prod_bij (fun i _ => Sigma.mk (σ.cycleOf i) i)
      · intro i hi
        have hc := (Finset.mem_filter.mp hi).2
        have hmove := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hF hc)
        refine Finset.mem_sigma.mpr ⟨hc, ?_⟩
        rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
        exact Equiv.Perm.mem_support.mp hmove
      · intro i _ j _ h
        exact congrArg Sigma.snd h
      · intro p hp
        obtain ⟨hc, hi⟩ := Finset.mem_sigma.mp hp
        have hci : σ.cycleOf p.2 = p.1 :=
          ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ p.1 (hF hc) p.2).mpr hi).symm
        refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci.symm ▸ hc⟩, ?_⟩
        exact Sigma.ext hci (heq_of_eq rfl)
      · intro _ _
        rfl
    _ = _ := Finset.prod_sigma F (fun c => c.support) (fun p => f p.2)

def orientedVertexCovariance (κ : ℂ) (σ : Equiv.Perm ι) (i : ι) : ℂ :=
  if σ i < i then κ else if i < σ i then conj κ else 1

def cycleCorrelation (κ : ℂ) (c : Equiv.Perm ι) : ℂ :=
  κ ^ cycleFallCount c * conj κ ^ cycleRiseCount c

theorem cycleCorrelation_eq_product (κ : ℂ) (c : Equiv.Perm ι) :
    (∏ i ∈ c.support, orientedVertexCovariance κ c i) = cycleCorrelation κ c := by
  classical
  have hfull : (∏ i ∈ c.support, orientedVertexCovariance κ c i) =
      ∏ i, orientedVertexCovariance κ c i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    simp [orientedVertexCovariance, Equiv.Perm.notMem_support.mp hi]
  have hentry (i : ι) : orientedVertexCovariance κ c i =
      (if c i < i then κ else 1) * (if i < c i then conj κ else 1) := by
    unfold orientedVertexCovariance
    rcases lt_trichotomy (c i) i with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, not_lt_of_ge h.le]
  rw [hfull]
  calc
    _ = ∏ i, (if c i < i then κ else 1) * (if i < c i then conj κ else 1) :=
      Finset.prod_congr rfl (fun i _ => hentry i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
        Finset.prod_const, Finset.prod_const]
      rfl

theorem cycleCorrelation_re (κ : ℂ) (c : Equiv.Perm ι) :
    1 + (cycleCorrelation κ c).re = directedCycleWeight κ c := by
  exact cycleWeight_swap κ (cycleFallCount c) (cycleRiseCount c)

theorem cycleCorrelation_inverse (κ : ℂ) (c : Equiv.Perm ι) :
    cycleCorrelation κ c⁻¹ = conj (cycleCorrelation κ c) := by
  unfold cycleCorrelation
  rw [← cycleRiseCount_inverse, ← cycleFallCount_inverse]
  simp only [map_mul, map_pow, starRingEnd_self_apply]
  ring

theorem product_selected_cycle_covariances (κ : ℂ) (σ : Equiv.Perm ι)
    (F : Finset (Equiv.Perm ι)) (hF : F ⊆ σ.cycleFactorsFinset) :
    (∏ i, if σ.cycleOf i ∈ F then orientedVertexCovariance κ σ i else 1) =
      ∏ c ∈ F, cycleCorrelation κ c := by
  rw [product_selected_cycle_supports σ F hF]
  apply Finset.prod_congr rfl
  intro c hc
  calc
    _ = ∏ i ∈ c.support, orientedVertexCovariance κ c i := by
      apply Finset.prod_congr rfl
      intro i hi
      unfold orientedVertexCovariance
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp (hF hc)).2 i hi]
    _ = _ := cycleCorrelation_eq_product κ c

def vertexOrientationFactor (κ : ℂ) (σ : Equiv.Perm ι)
    (F G : Finset (Equiv.Perm ι)) (i : ι) : ℂ :=
  orientationGramFactor (fun _ : Equiv.Perm ι => orientedVertexCovariance κ σ i)
    F G (σ.cycleOf i)

theorem product_cycle_vertexOrientationFactors (κ : ℂ) {σ c : Equiv.Perm ι}
    (hc : c ∈ σ.cycleFactorsFinset) (F G : Finset (Equiv.Perm ι)) :
    (∏ i ∈ c.support, vertexOrientationFactor κ σ F G i) =
      orientationGramFactor (cycleCorrelation κ) F G c := by
  classical
  have hprod : (∏ i ∈ c.support, vertexOrientationFactor κ σ F G i) =
      ∏ i ∈ c.support, orientationGramFactor
        (fun _ : Equiv.Perm ι => orientedVertexCovariance κ c i) F G c := by
    apply Finset.prod_congr rfl
    intro i hi
    have hci : σ.cycleOf i = c :=
      ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc i).mpr hi).symm
    unfold vertexOrientationFactor orientedVertexCovariance
    rw [hci, (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hi]
  rw [hprod]
  unfold orientationGramFactor
  by_cases hf : c ∈ F <;> by_cases hg : c ∈ G
  · simp [hf, hg]
  · simp only [hf, hg, ite_true, ite_false, ← map_prod, cycleCorrelation_eq_product]
  · simp only [hf, hg, ite_true, ite_false, cycleCorrelation_eq_product]
  · simp [hf, hg]

theorem product_long_cycle_vertexOrientationFactors (κ : ℂ) (σ : Equiv.Perm ι)
    (F G : Finset (Equiv.Perm ι)) :
    (∏ i, if σ (σ i) ≠ i then vertexOrientationFactor κ σ F G i else 1) =
      ∏ c ∈ longCycleFactors σ, orientationGramFactor (cycleCorrelation κ) F G c := by
  classical
  simp_rw [← cycleOf_mem_longCycleFactors_iff]
  rw [product_selected_cycle_supports σ (longCycleFactors σ) (Finset.filter_subset _ _)]
  apply Finset.prod_congr rfl
  intro c hc
  exact product_cycle_vertexOrientationFactors κ (Finset.mem_filter.mp hc).1 F G

end EllipticLaw
