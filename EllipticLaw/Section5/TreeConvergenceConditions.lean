module

public import EllipticLaw.Section5.TreeWeights
public import EllipticLaw.Section5.ProfileSymmetrization

/-! # The deterministic hypotheses of the two tree criteria

The reduction from unmarked to marked trees in zero diagonal field is proved
here. The spectral implication of the marked criterion is a separate result.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def TreeWeightConvergence (S : GeneralProfileSequence) : Prop :=
  ∀ m (T : SimpleGraph (Fin (m + 1))), T.IsTree → ∃ c : ℝ,
    Tendsto (fun n => treeWeight T (meanSymmetricProfile (S.S n))
      (meanSymmetricProfile_symmetric (S.S n))) atTop (nhds c)

def MarkedTreeWeightConvergence (S : GeneralProfileSequence)
    (a : (n : ℕ) → Fin (n + 1) → ℂ) : Prop :=
  ∀ m (T : SimpleGraph (Fin (m + 1))), T.IsTree → ∀ k ℓ : Fin (m + 1) → ℕ,
    ∃ c : ℂ, Tendsto (fun n => markedTreeWeight T (meanSymmetricProfile (S.S n))
      (meanSymmetricProfile_symmetric (S.S n)) (a n) k ℓ) atTop (nhds c)

theorem unmarked_limits_give_zeroField_marked_limits (S : GeneralProfileSequence)
    (hTree : TreeWeightConvergence S) : MarkedTreeWeightConvergence S (fun _ _ => 0) := by
  classical
  intro m T hT k ℓ
  by_cases hMark : ∃ v, k v ≠ 0 ∨ ℓ v ≠ 0
  · refine ⟨0, ?_⟩
    simpa only [fun n => markedTreeWeight_zero_field T (meanSymmetricProfile (S.S n))
      (meanSymmetricProfile_symmetric (S.S n)) k ℓ hMark] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  · have hk : k = fun _ => 0 := by
      funext v
      by_contra hv
      exact hMark ⟨v, Or.inl hv⟩
    have hℓ : ℓ = fun _ => 0 := by
      funext v
      by_contra hv
      exact hMark ⟨v, Or.inr hv⟩
    obtain ⟨c, hc⟩ := hTree m T hT
    refine ⟨(c : ℂ), ?_⟩
    rw [hk, hℓ]
    simpa only [markedTreeWeight_zero_marks] using!
      Complex.continuous_ofReal.continuousAt.tendsto.comp hc

end EllipticLaw.Section5
