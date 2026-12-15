module

public import EllipticLaw.Section5.LayerPermutations

/-! # Equal active-layer counts forced by a permutation around a block cycle -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finRotate_invariant_constant {A : Type*} {n : ℕ} (f : Fin (n + 1) → A)
    (hf : ∀ i, f (finRotate (n + 1) i) = f i) (i : Fin (n + 1)) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i hi =>
    have hh := hf i.castSucc
    have hR : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [hR] at hh
    exact hh.trans hi

theorem cycle_layer_fiber_card_eq [Fintype ι] {n : ℕ} (layer : ι → Fin (n + 1))
    (π : LayerRespectingPermutation layer (finRotate (n + 1))) (k : Fin (n + 1)) :
    Fintype.card {i : ι // layer i = k} = Fintype.card {i : ι // layer i = 0} :=
  finRotate_invariant_constant (fun k => Fintype.card {i : ι // layer i = k})
    (fun k => (layer_fiber_card_invariant layer (finRotate (n + 1)) π k).symm) k

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

def activeLayer (I : Finset (κ × β)) (k : κ) : Finset β :=
  Finset.univ.filter (fun b => (k, b) ∈ I)

def activeLayerCoordinates (I : Finset (κ × β)) (k : κ) :
    {p : ↥I // p.val.1 = k} ≃ ↥(activeLayer I k) where
  toFun p := ⟨p.val.val.2, by
    simp only [activeLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh := p.val.property
    have he : (k, p.val.val.2) = p.val.val := Prod.ext p.property.symm rfl
    rwa [he]⟩
  invFun b := ⟨⟨(k, b.val), by
    simpa only [activeLayer, Finset.mem_filter, Finset.mem_univ, true_and] using b.property⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv b := by apply Subtype.ext; rfl

theorem activeLayer_card_eq_fiber (I : Finset (κ × β)) (k : κ) :
    (activeLayer I k).card = Fintype.card {p : ↥I // p.val.1 = k} := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (activeLayerCoordinates I k)).symm

theorem active_layer_count_constant {n : ℕ} (I : Finset (Fin (n + 1) × β))
    (π : LayerRespectingPermutation (fun p : ↥I => p.val.1) (finRotate (n + 1)))
    (k : Fin (n + 1)) : (activeLayer I k).card = (activeLayer I 0).card := by
  rw [activeLayer_card_eq_fiber, activeLayer_card_eq_fiber]
  exact cycle_layer_fiber_card_eq (fun p : ↥I => p.val.1) π k

end EllipticLaw.Section5
