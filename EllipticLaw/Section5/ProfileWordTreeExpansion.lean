module

public import EllipticLaw.Section5.PlaneTreeRootMarks

/-! # Finite contraction trees for formal diagonal/circular star words

The literal Fock expectation and normalized C-star word trace are identified
with this expansion in ProfileWordTreeMoments and ProfileWordCStarEmbedding.
-/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

inductive ProfileStarLetter where
  | diagonal : Bool → ProfileStarLetter
  | circular : Bool → ProfileStarLetter
  deriving DecidableEq

def profileWordTreeExpansion : List ProfileStarLetter → List MarkedPlaneTree
  | [] => [.vertex 0 0]
  | .diagonal false :: W => (profileWordTreeExpansion W).map (shiftPlaneRootMarks 1 0)
  | .diagonal true :: W => (profileWordTreeExpansion W).map (shiftPlaneRootMarks 0 1)
  | .circular b :: W => (List.ofFn (fun k : Fin W.length =>
      if W.get k = .circular (!b) then
        (profileWordTreeExpansion (W.take k.val)).flatMap (fun branch =>
          (profileWordTreeExpansion (W.drop (k.val + 1))).map (fun trunk => .attach branch trunk))
      else [])).flatten
termination_by W => W.length
decreasing_by
  all_goals simp_wf
  all_goals omega

def profileWordTreeValue {ι : Type*} [Fintype ι] (S : Profile ι) (a : ι → ℂ)
    (W : List ProfileStarLetter) : ℂ :=
  ((profileWordTreeExpansion W).map (fun t => markedPlaneWeight t S a)).sum

theorem finite_plane_tree_sum_converges (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (ts : List MarkedPlaneTree) :
    ∃ c : ℂ, Tendsto (fun n => (ts.map (fun t =>
      markedPlaneWeight t (meanSymmetricProfile (S.S n)) (a n))).sum) atTop (nhds c) := by
  induction ts with
  | nil => exact ⟨0, tendsto_const_nhds⟩
  | cons t ts ht =>
    obtain ⟨c, hc⟩ := markedPlaneWeight_converges_of_marked_trees S a hMarked t
    obtain ⟨d, hd⟩ := ht
    exact ⟨c + d, by simpa only [List.map_cons, List.sum_cons] using hc.add hd⟩

theorem profileWordTreeValue_converges (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (W : List ProfileStarLetter) :
    ∃ c : ℂ, Tendsto (fun n => profileWordTreeValue (meanSymmetricProfile (S.S n)) (a n) W)
      atTop (nhds c) :=
  finite_plane_tree_sum_converges S a hMarked (profileWordTreeExpansion W)

end EllipticLaw.Section5
