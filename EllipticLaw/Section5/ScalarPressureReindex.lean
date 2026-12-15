module

public import EllipticLaw.Section5.ZeroPaddingPressure

/-! # Scalar permanent pressure is invariant under an index equivalence -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem scalarPermanentPressure_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : Profile ι) (e : κ ≃ ι) (t : ℝ) :
    scalarPermanentPressure (fun i j => S (e i) (e j)) t = scalarPermanentPressure S t := by
  have hMat : activityMatrix (fun i j => S (e i) (e j)) (fun _ => Real.exp t) =
      fun i j => activityMatrix S (fun _ => Real.exp t) (e i) (e j) := by
    funext i j
    simp only [activityMatrix, Matrix.add_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  unfold scalarPermanentPressure
  rw [hMat, permanent_reindex_equiv, Fintype.card_congr e]

end EllipticLaw.Section5
