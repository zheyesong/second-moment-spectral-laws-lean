module

public import EllipticLaw.Section5.ColumnConstantPermanent
public import EllipticLaw.Section5.UniformActiveLayers
public import EllipticLaw.Section4.PrincipalExpansion

/-! # Principal permanents of the finite weighted block cycle -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

theorem active_cycleLinkWeight_product (σ : Equiv.Perm κ) (c : κ) (w : β → ℝ)
    (I : Finset (κ × β)) (K : ℕ) (h : ∀ k, (activeLayer I k).card = K) :
    (∏ k, ∏ j : Fin K, cycleLinkWeight c w k
      (activeLayerFinEquiv I K h (σ k) j).val) =
        ∏ b ∈ activeLayer I (σ c), w b := by
  classical
  have hTerm (k : κ) : (∏ j : Fin K, cycleLinkWeight c w k
      (activeLayerFinEquiv I K h (σ k) j).val) =
      if k = c then ∏ b ∈ activeLayer I (σ c), w b else 1 := by
    by_cases hk : k = c
    · subst k
      simp only [cycleLinkWeight, ite_true]
      exact ((activeLayerFinEquiv I K h (σ c)).prod_comp (fun b => w b.val)).trans
        (Finset.prod_coe_sort _ _)
    · simp only [cycleLinkWeight, hk, ite_false, Finset.prod_const_one]
  simp_rw [hTerm]
  rw [Finset.prod_eq_single c]
  · simp only [ite_true]
  · intro k _ hk
    exact if_neg hk
  · simp

theorem weightedCycleProfile_principal_permanent [Nonempty β]
    (σ : Equiv.Perm κ) (c : κ) (w : β → ℝ) (I : Finset (κ × β))
    (K : ℕ) (h : ∀ k, (activeLayer I k).card = K) :
    Matrix.permanent (fun i j : ↥I => weightedCycleProfile σ c w i.val j.val) =
      (Nat.factorial K : ℝ) ^ Fintype.card κ /
        (Fintype.card β : ℝ) ^ (Fintype.card κ * K) *
          ∏ b ∈ activeLayer I (σ c), w b := by
  classical
  let e := uniformActiveLayerEquiv I K h
  have hMat : (fun i j : κ × Fin K => weightedCycleProfile σ c w (e i).val (e j).val) =
      layerBlockMatrix σ (fun k _ j => cycleLinkWeight c w k
        (activeLayerFinEquiv I K h (σ k) j).val / Fintype.card β) := by
    funext i j
    change (if j.1 = σ i.1 then cycleLinkWeight c w i.1
      (activeLayerFinEquiv I K h j.1 j.2).val / Fintype.card β else 0) = _
    unfold layerBlockMatrix
    by_cases hij : j.1 = σ i.1
    · simp only [hij, ite_true]
      rw [hij]
    · simp only [hij, ite_false]
  rw [← permanent_reindex_equiv (fun i j : ↥I => weightedCycleProfile σ c w i.val j.val) e]
  rw [hMat, permanent_layerColumnMatrix]
  simp only [Fintype.card_fin, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ]
  rw [active_cycleLinkWeight_product, ← pow_mul, Nat.mul_comm K]
  ring

theorem weightedCycleProfile_principal_permanent_zero [Nonempty β] {L : ℕ}
    (c : Fin (L + 1)) (w : β → ℝ) (I : Finset (Fin (L + 1) × β))
    (k : Fin (L + 1)) (hk : (activeLayer I k).card ≠ (activeLayer I 0).card) :
    Matrix.permanent (fun i j : ↥I =>
      weightedCycleProfile (finRotate (L + 1)) c w i.val j.val) = 0 := by
  classical
  rw [permanent_eq_row_permutation_sum]
  apply Finset.sum_eq_zero
  intro π _
  have hBad : ¬∀ i : ↥I, (π i).val.1 = finRotate (L + 1) i.val.1 := by
    intro hGood
    exact hk (active_layer_count_constant I ⟨π, hGood⟩ k)
  obtain ⟨i, hi⟩ := not_forall.mp hBad
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact if_neg hi

end EllipticLaw.Section5
