module

public import EllipticLaw.Section5.ProfileWordTreeExpansion
public import Mathlib.Algebra.BigOperators.Ring.List

/-! # Exact message recursion of the finite star-word contraction trees -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι]

def profileWordTreeMessage (S : Profile ι) (a : ι → ℂ) (W : List ProfileStarLetter) (i : ι) : ℂ :=
  ((profileWordTreeExpansion W).map (fun t => markedPlaneMessage t S a i)).sum

theorem profileWordTreeMessage_nil (S : Profile ι) (a : ι → ℂ) (i : ι) :
    profileWordTreeMessage S a [] i = 1 := by
  simp only [profileWordTreeMessage, profileWordTreeExpansion, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, markedPlaneMessage, pow_zero, mul_one, add_zero]

theorem profileWordTreeMessage_diagonal (S : Profile ι) (a : ι → ℂ)
    (W : List ProfileStarLetter) (i : ι) :
    profileWordTreeMessage S a (.diagonal false :: W) i = a i * profileWordTreeMessage S a W i := by
  simp only [profileWordTreeMessage, profileWordTreeExpansion, List.map_map, Function.comp_def,
    markedPlaneMessage_shift_root, pow_one, pow_zero, mul_one, List.sum_map_mul_left]

theorem profileWordTreeMessage_diagonal_star (S : Profile ι) (a : ι → ℂ)
    (W : List ProfileStarLetter) (i : ι) :
    profileWordTreeMessage S a (.diagonal true :: W) i = star (a i) * profileWordTreeMessage S a W i := by
  simp only [profileWordTreeMessage, profileWordTreeExpansion, List.map_map, Function.comp_def,
    markedPlaneMessage_shift_root, pow_one, pow_zero, one_mul, List.sum_map_mul_left]

theorem attached_plane_tree_message_sum (S : Profile ι) (a : ι → ℂ)
    (ts us : List MarkedPlaneTree) (i : ι) :
    ((ts.flatMap (fun b => us.map (fun t => MarkedPlaneTree.attach b t))).map
      (fun t => markedPlaneMessage t S a i)).sum =
      treeMessageStep S (fun j => (ts.map (fun t => markedPlaneMessage t S a j)).sum)
        (fun j => (us.map (fun t => markedPlaneMessage t S a j)).sum) i := by
  rw [treeMessageStep_list_sum_left]
  simp_rw [treeMessageStep_list_sum_right]
  induction ts with
  | nil => simp
  | cons t ts ht =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, markedPlaneMessage] at ht ⊢
    rw [ht]

theorem profileWordTreeMessage_circular (S : Profile ι) (a : ι → ℂ)
    (b : Bool) (W : List ProfileStarLetter) (i : ι) :
    profileWordTreeMessage S a (.circular b :: W) i =
      ∑ k : Fin W.length, if W.get k = .circular (!b) then
        treeMessageStep S (profileWordTreeMessage S a (W.take k.val))
          (profileWordTreeMessage S a (W.drop (k.val + 1))) i else 0 := by
  unfold profileWordTreeMessage
  rw [profileWordTreeExpansion]
  simp only [List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : W.get k = .circular (!b)
  · rw [if_pos hk, if_pos hk]
    exact attached_plane_tree_message_sum S a _ _ i
  · simp only [if_neg hk, List.map_nil, List.sum_nil]

end EllipticLaw.Section5
