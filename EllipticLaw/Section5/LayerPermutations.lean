module

public import EllipticLaw.Section5.WeightedCycleProfiles
public import Mathlib.Data.Fintype.Perm

/-! # Permutations transporting one finite layer to its prescribed successor -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ β : Type*}

def LayerRespectingPermutation (layer : ι → κ) (σ : Equiv.Perm κ) :=
  {π : Equiv.Perm ι // ∀ i, layer (π i) = σ (layer i)}

instance layerRespectingPermutationFintype [Fintype ι] (layer : ι → κ) (σ : Equiv.Perm κ) :
    Fintype (LayerRespectingPermutation layer σ) := by
  classical
  unfold LayerRespectingPermutation
  infer_instance

def layerFiberEquiv (layer : ι → κ) (σ : Equiv.Perm κ)
    (π : LayerRespectingPermutation layer σ) (k : κ) :
    {i : ι // layer i = k} ≃ {i : ι // layer i = σ k} where
  toFun i := ⟨π.val i, (π.property i).trans (congrArg σ i.property)⟩
  invFun j := ⟨π.val.symm j, σ.injective (by
    rw [← π.property (π.val.symm j), π.val.apply_symm_apply]
    exact j.property)⟩
  left_inv i := by apply Subtype.ext; exact π.val.symm_apply_apply i
  right_inv j := by apply Subtype.ext; exact π.val.apply_symm_apply j

theorem layer_fiber_card_invariant [Fintype ι] [DecidableEq κ] (layer : ι → κ) (σ : Equiv.Perm κ)
    (π : LayerRespectingPermutation layer σ) (k : κ) :
    Fintype.card {i : ι // layer i = k} = Fintype.card {i : ι // layer i = σ k} := by
  classical
  exact Fintype.card_congr (layerFiberEquiv layer σ π k)

def layerFiberCoordinates (k : κ) : {p : κ × β // p.1 = k} ≃ β where
  toFun p := p.val.2
  invFun b := ⟨(k, b), rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  right_inv b := rfl

def layerPermutationFiber (σ : Equiv.Perm κ)
    (π : LayerRespectingPermutation (Prod.fst : κ × β → κ) σ) (k : κ) : Equiv.Perm β :=
  (layerFiberCoordinates k).symm.trans
    ((layerFiberEquiv Prod.fst σ π k).trans (layerFiberCoordinates (σ k)))

def permutationFromLayerFibers (σ : Equiv.Perm κ) (F : κ → Equiv.Perm β) :
    LayerRespectingPermutation (Prod.fst : κ × β → κ) σ :=
  ⟨{ toFun := fun p => (σ p.1, F p.1 p.2)
     invFun := fun p => (σ.symm p.1, (F (σ.symm p.1)).symm p.2)
     left_inv := by intro p; simp only [Equiv.symm_apply_apply]
     right_inv := by intro p; simp only [Equiv.apply_symm_apply] }, fun _ => rfl⟩

def layerPermutationEquiv (σ : Equiv.Perm κ) :
    LayerRespectingPermutation (Prod.fst : κ × β → κ) σ ≃ (κ → Equiv.Perm β) where
  toFun π := layerPermutationFiber σ π
  invFun F := permutationFromLayerFibers σ F
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    exact Prod.ext (π.property p).symm rfl
  right_inv F := by
    funext k
    apply Equiv.ext
    intro b
    rfl

theorem layer_permutation_card [Fintype κ] [Fintype β] (σ : Equiv.Perm κ) :
    Fintype.card (LayerRespectingPermutation (Prod.fst : κ × β → κ) σ) =
      (Nat.factorial (Fintype.card β)) ^ Fintype.card κ := by
  classical
  rw [Fintype.card_congr (layerPermutationEquiv σ), Fintype.card_fun, Fintype.card_perm]

end EllipticLaw.Section5
