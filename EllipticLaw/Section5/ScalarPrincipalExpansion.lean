module

public import EllipticLaw.Section4.PrincipalExpansion
public import Mathlib.Data.Fintype.EquivFin

/-! # Scalar diagonal expansion without an order hypothesis on the index set -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem permanent_scalar_principal_expansion {ι : Type*} [Fintype ι] [dec : DecidableEq ι]
    (S : Profile ι) (q : ℝ) :
    Matrix.permanent (S + Matrix.diagonal (fun _ => q)) =
      ∑ I : Finset ι, Matrix.permanent (fun i j : ↥I => S i.val j.val) *
        q ^ (Fintype.card ι - I.card) := by
  let ord : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hDec : dec = @LinearOrder.toDecidableEq ι ord := Subsingleton.elim _ _
  cases hDec
  letI : LinearOrder ι := ord
  have h := Section4.permanent_activity_principal_expansion S (fun _ => q)
  simpa only [Section4.activityMatrix, permanentOn, Finset.prod_const,
    Finset.card_compl] using h

end EllipticLaw.Section5
