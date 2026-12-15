module

public import EllipticLaw.Section5.ActiveLayerCounts
public import Mathlib.Data.Fintype.EquivFin

/-! # Coordinates for finite active sets with equally sized layers -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]

@[simp] theorem mem_activeLayer (I : Finset (κ × β)) (k : κ) (b : β) :
    b ∈ activeLayer I k ↔ (k, b) ∈ I := by
  simp only [activeLayer, Finset.mem_filter, Finset.mem_univ, true_and]

def activeLayerFinEquiv (I : Finset (κ × β)) (K : ℕ)
    (h : ∀ k, (activeLayer I k).card = K) (k : κ) :
    Fin K ≃ ↥(activeLayer I k) := (Finset.equivFinOfCardEq (h k)).symm

def uniformActiveLayerEquiv (I : Finset (κ × β)) (K : ℕ)
    (h : ∀ k, (activeLayer I k).card = K) : (κ × Fin K) ≃ ↥I where
  toFun p := ⟨(p.1, (activeLayerFinEquiv I K h p.1 p.2).val),
    (mem_activeLayer I _ _).mp (activeLayerFinEquiv I K h p.1 p.2).property⟩
  invFun p := (p.val.1, (activeLayerFinEquiv I K h p.val.1).symm
    ⟨p.val.2, (mem_activeLayer I _ _).mpr p.property⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact (activeLayerFinEquiv I K h p.1).symm_apply_apply p.2
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((activeLayerFinEquiv I K h p.val.1).apply_symm_apply
        ⟨p.val.2, (mem_activeLayer I _ _).mpr p.property⟩)

@[simp] theorem uniformActiveLayerEquiv_layer (I : Finset (κ × β)) (K : ℕ)
    (h : ∀ k, (activeLayer I k).card = K) (p : κ × Fin K) :
    (uniformActiveLayerEquiv I K h p).val.1 = p.1 := rfl

theorem uniform_active_card (I : Finset (κ × β)) (K : ℕ)
    (h : ∀ k, (activeLayer I k).card = K) : I.card = Fintype.card κ * K := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (uniformActiveLayerEquiv I K h)]
  simp only [Fintype.card_prod, Fintype.card_fin]

end EllipticLaw.Section5
