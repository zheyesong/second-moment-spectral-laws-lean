module

public import EllipticLaw.Section5.TreeWeightReindex

/-! # The stated marked-tree hypothesis applies to arbitrary finite vertex types -/

@[expose] public section
noncomputable section
open Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem markedTreeWeightConvergence_finite (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsTree) (k ℓ : V → ℕ) :
    ∃ c : ℂ, Tendsto (fun n => markedTreeWeight G (meanSymmetricProfile (S.S n))
      (meanSymmetricProfile_symmetric (S.S n)) (a n) k ℓ) atTop (nhds c) := by
  let m := Fintype.card V - 1
  have hCard : Fintype.card V = m + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e : V ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hCard
  have hTree : (G.map e.toEmbedding).IsTree := (SimpleGraph.Iso.map e G).isTree_iff.mp hG
  obtain ⟨c, hc⟩ := hMarked m (G.map e.toEmbedding) hTree
    (fun v => k (e.symm v)) (fun v => ℓ (e.symm v))
  refine ⟨c, hc.congr' (Eventually.of_forall (fun n => ?_))⟩
  exact markedTreeWeight_map_equiv G e _ _ (a n) k ℓ

theorem markedPlaneGraph_weights_converge (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) (hMarked : MarkedTreeWeightConvergence S a)
    (t : MarkedPlaneTree) :
    ∃ c : ℂ, Tendsto (fun n => markedTreeWeight (markedPlaneGraph t)
      (meanSymmetricProfile (S.S n)) (meanSymmetricProfile_symmetric (S.S n))
      (a n) (markedPlaneFirstMark t) (markedPlaneSecondMark t)) atTop (nhds c) :=
  markedTreeWeightConvergence_finite S a hMarked (markedPlaneGraph t) (markedPlaneGraph_isTree t)
    (markedPlaneFirstMark t) (markedPlaneSecondMark t)

end EllipticLaw.Section5
