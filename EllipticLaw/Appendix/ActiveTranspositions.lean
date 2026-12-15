module

public import EllipticLaw.Appendix.PermutationCycleWeights
public import EllipticLaw.Appendix.SupportRigidity

/-!
# Appendix A.1: active unordered transpositions and permutation two-cycles

With the inactive permutation erased, the active transposition blocks are in
bijection with the actual cycle factors of length two.
-/

@[expose] public section

noncomputable section

namespace EllipticLaw

variable {n : ℕ}

def activeTranspositionEdges (B : Finset (MatrixBlockIndex n)) (σ : Equiv.Perm (Fin n)) :
    Finset (UpperEdge n) :=
  Finset.univ.filter (fun e => Sum.inr e ∈ B ∧ σ e.1.1 = e.1.2 ∧ σ e.1.2 = e.1.1)

def activeTranspositionCount (B : Finset (MatrixBlockIndex n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (activeTranspositionEdges B σ).card

theorem SupportCompatible.activeTranspositionEdges_eq
    {σ π : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hπ : SupportCompatible π B) :
    activeTranspositionEdges B σ = activeTranspositionEdges B π := by
  ext e
  simp only [activeTranspositionEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, ht⟩
    exact ⟨he, (hσ.active_transposition_iff hπ e he).mp ht⟩
  · rintro ⟨he, ht⟩
    exact ⟨he, (hσ.active_transposition_iff hπ e he).mpr ht⟩

theorem SupportCompatible.activeTranspositionCount_eq_cycleCount
    {σ : Equiv.Perm (Fin n)} {B : Finset (MatrixBlockIndex n)}
    (hσ : SupportCompatible σ B) (hout : ∀ i ∉ supportVertices B, σ i = i) :
    activeTranspositionCount B σ = transpositionCycleCount σ := by
  classical
  unfold activeTranspositionCount transpositionCycleCount
  apply Finset.card_bij (fun e _ => Equiv.swap e.1.1 e.1.2)
  · intro e he
    obtain ⟨heB, hf, hb⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨?_, Equiv.Perm.card_support_swap (ne_of_lt e.property)⟩
    apply Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
    refine ⟨Equiv.Perm.isCycle_swap (ne_of_lt e.property), ?_⟩
    intro i hi
    rw [Equiv.Perm.support_swap (ne_of_lt e.property)] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa using hf.symm
    · simpa using hb.symm
  · intro e he f hf heq
    have het := (Finset.mem_filter.mp he).2
    have hft := (Finset.mem_filter.mp hf).2
    have hs := congrArg Equiv.Perm.support heq
    rw [Equiv.Perm.support_swap (ne_of_lt e.property),
      Equiv.Perm.support_swap (ne_of_lt f.property)] at hs
    have hm : e.1.1 ∈ ({f.1.1, f.1.2} : Finset (Fin n)) := hs ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · apply Subtype.ext
      apply Prod.ext h
      exact het.2.1.symm.trans ((congrArg σ h).trans hft.2.1)
    · have h2 : e.1.2 = f.1.1 := het.2.1.symm.trans ((congrArg σ h).trans hft.2.2)
      have hlt : f.1.2 < f.1.1 := by simpa only [h, h2] using e.property
      exact False.elim (lt_asymm f.property hlt)
  · intro c hc
    obtain ⟨hcf, hcard⟩ := Finset.mem_filter.mp hc
    obtain ⟨a, b, hab, rfl⟩ := Equiv.Perm.card_support_eq_two.mp hcard
    have ha : σ a = b := by
      have h := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 a
        (by rw [Equiv.Perm.support_swap hab]; simp)
      simpa using h.symm
    have hb : σ b = a := by
      have h := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 b
        (by rw [Equiv.Perm.support_swap hab]; simp)
      simpa using h.symm
    have hia : a ∈ supportVertices B := by
      by_contra hn
      exact hab ((hout a hn).symm.trans ha)
    have hib : b ∈ supportVertices B := by
      by_contra hn
      exact hab ((hout b hn).symm.trans hb).symm
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · let e : UpperEdge n := ⟨(a, b), hlt⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact ⟨(hσ.pair_active_iff e).mpr ⟨Or.inr ha, hia⟩, ha, hb⟩
    · let e : UpperEdge n := ⟨(b, a), hgt⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.swap_comm _ _⟩
      exact ⟨(hσ.pair_active_iff e).mpr ⟨Or.inr hb, hib⟩, hb, ha⟩

end EllipticLaw
