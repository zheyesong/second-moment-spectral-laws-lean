module

public import EllipticLaw.Section5.RootedMarkedGraphMessages
public import EllipticLaw.Section5.FiniteTreeConvergence

/-! # Exact identification of recursive plane messages with the paper's graph weights -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def unitLabelEquiv (ι : Type*) : (Unit → ι) ≃ ι where
  toFun φ := φ ()
  invFun i := fun _ => i
  left_inv φ := by funext u; cases u; rfl
  right_inv _ := rfl

theorem rootedMarkedGraphMessage_vertex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Profile ι) (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) (k ℓ : ℕ) (i : ι) :
    rootedMarkedGraphMessage (⊥ : SimpleGraph Unit) S hSym a (fun _ => k) (fun _ => ℓ) () i =
      a i ^ k * star (a i) ^ ℓ := by
  classical
  unfold rootedMarkedGraphMessage
  calc
    _ = ∑ j : ι, if j = i then a j ^ k * star (a j) ^ ℓ else 0 := by
      apply Fintype.sum_equiv (unitLabelEquiv ι)
      intro φ
      change (if φ () = i then _ else 0) = (if φ () = i then _ else 0)
      by_cases hφ : φ () = i
      · rw [if_pos hφ, if_pos hφ]
        simp only [markedGraphLabelWeight, graphEdgeProduct_bot, one_mul, Fintype.prod_unique]
        rfl
      · rw [if_neg hφ, if_neg hφ]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem markedPlaneGraph_message_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Profile ι) (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) (t : MarkedPlaneTree) :
    rootedMarkedGraphMessage (markedPlaneGraph t) S hSym a (markedPlaneFirstMark t)
      (markedPlaneSecondMark t) (markedPlaneRoot t) = markedPlaneMessage t S a := by
  induction t with
  | vertex k ℓ =>
    funext i
    exact rootedMarkedGraphMessage_vertex S hSym a k ℓ i
  | attach branch trunk hb ht =>
    funext i
    have hh := rootedMarkedGraphMessage_sum_sup_edge (markedPlaneGraph branch) (markedPlaneGraph trunk)
      (markedPlaneRoot branch) (markedPlaneRoot trunk) S hSym a
      (markedPlaneFirstMark branch) (markedPlaneSecondMark branch)
      (markedPlaneFirstMark trunk) (markedPlaneSecondMark trunk) i
    rw [hb, ht] at hh
    simpa only [markedPlaneGraph, markedPlaneFirstMark_attach, markedPlaneSecondMark_attach, markedPlaneRoot,
      markedPlaneMessage, markedPlaneVertices, markedPlaneVerticesFintype, markedPlaneVerticesDecidableEq] using hh

theorem markedPlaneWeight_eq_markedTreeWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Profile ι) (hSym : ∀ i j, S i j = S j i) (a : ι → ℂ) (t : MarkedPlaneTree) :
    markedPlaneWeight t S a = markedTreeWeight (markedPlaneGraph t) S hSym a
      (markedPlaneFirstMark t) (markedPlaneSecondMark t) := by
  unfold markedPlaneWeight
  rw [markedTreeWeight_eq_label_average,
    ← rootedMarkedGraphMessage_sum (markedPlaneGraph t) S hSym a
      (markedPlaneFirstMark t) (markedPlaneSecondMark t) (markedPlaneRoot t),
    markedPlaneGraph_message_eq]

theorem markedPlaneWeight_converges_of_marked_trees (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (t : MarkedPlaneTree) :
    ∃ c : ℂ, Tendsto (fun n => markedPlaneWeight t (meanSymmetricProfile (S.S n)) (a n))
      atTop (nhds c) := by
  obtain ⟨c, hc⟩ := markedPlaneGraph_weights_converge S a hMarked t
  exact ⟨c, hc.congr' (Eventually.of_forall (fun n =>
    (markedPlaneWeight_eq_markedTreeWeight (meanSymmetricProfile (S.S n))
      (meanSymmetricProfile_symmetric (S.S n)) (a n) t).symm))⟩

end EllipticLaw.Section5
