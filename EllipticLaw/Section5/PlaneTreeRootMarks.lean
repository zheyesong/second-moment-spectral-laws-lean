module

public import EllipticLaw.Section5.PlaneTreeGraphWeights

/-! # Root marks and linearity for the finite contraction-tree expansion -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def shiftPlaneRootMarks (k ℓ : ℕ) : MarkedPlaneTree → MarkedPlaneTree
  | .vertex k' ℓ' => .vertex (k + k') (ℓ + ℓ')
  | .attach branch trunk => .attach branch (shiftPlaneRootMarks k ℓ trunk)

theorem markedPlaneMessage_shift_root {ι : Type*} [Fintype ι] (S : Profile ι) (a : ι → ℂ)
    (k ℓ : ℕ) (t : MarkedPlaneTree) :
    markedPlaneMessage (shiftPlaneRootMarks k ℓ t) S a =
      fun i => (a i ^ k * star (a i) ^ ℓ) * markedPlaneMessage t S a i := by
  induction t with
  | vertex k' ℓ' =>
    funext i
    simp only [shiftPlaneRootMarks, markedPlaneMessage, pow_add]
    ring
  | attach branch trunk _ ht =>
    funext i
    change treeWeightedMessage S (markedPlaneMessage branch S a) i *
      markedPlaneMessage (shiftPlaneRootMarks k ℓ trunk) S a i =
      (a i ^ k * star (a i) ^ ℓ) *
        (treeWeightedMessage S (markedPlaneMessage branch S a) i * markedPlaneMessage trunk S a i)
    rw [ht]
    ring

theorem treeMessageStep_list_sum_left {ι α : Type*} [Fintype ι] (S : Profile ι)
    (f : α → ι → ℂ) (g : ι → ℂ) (ts : List α) :
    treeMessageStep S (fun i => (ts.map (fun t => f t i)).sum) g =
      fun i => (ts.map (fun t => treeMessageStep S (f t) g i)).sum := by
  induction ts with
  | nil => funext i; simp [treeMessageStep, treeWeightedMessage]
  | cons t ts ht =>
    funext i
    have hh := congrFun ht i
    simp only [List.map_cons, List.sum_cons, treeMessageStep, treeWeightedMessage,
      mul_add, Finset.sum_add_distrib, add_mul] at hh ⊢
    rw [hh]

theorem treeMessageStep_list_sum_right {ι α : Type*} [Fintype ι] (S : Profile ι)
    (f : ι → ℂ) (g : α → ι → ℂ) (ts : List α) :
    treeMessageStep S f (fun i => (ts.map (fun t => g t i)).sum) =
      fun i => (ts.map (fun t => treeMessageStep S f (g t) i)).sum := by
  induction ts with
  | nil => funext i; simp [treeMessageStep]
  | cons t ts ht =>
    funext i
    have hh := congrFun ht i
    simp only [List.map_cons, List.sum_cons, treeMessageStep, mul_add] at hh ⊢
    rw [hh]

end EllipticLaw.Section5
