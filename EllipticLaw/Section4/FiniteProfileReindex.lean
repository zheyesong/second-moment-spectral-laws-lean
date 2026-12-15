module

public import EllipticLaw.Section4.FockProfileBlowup
public import EllipticLaw.Section4.ProfileBlowupBounds
public import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # Relabeling finite profiles and their deterministic potentials -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def profileReindex (e : ι ≃ κ) (S : Profile ι) : Profile κ :=
  Matrix.of fun i j => S (e.symm i) (e.symm j)

theorem profileReindex_nonneg (e : ι ≃ κ) {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ profileReindex e S i j := fun i j => hS _ _

theorem dysonG_profileReindex (e : ι ≃ κ) (S : Profile ι) (v : ι → ℝ) (η : ℝ) (i : κ) :
    dysonG (profileReindex e S) (fun j => v (e.symm j)) η i = dysonG S v η (e.symm i) := by
  change η + (∑ j : κ, S (e.symm i) (e.symm j) * v (e.symm j)) = _
  rw [e.symm.sum_comp (fun j => S (e.symm i) j * v j)]
  rfl

theorem dysonL_profileReindex (e : ι ≃ κ) (S : Profile ι) (u : ι → ℝ) (η : ℝ) (i : κ) :
    dysonL (profileReindex e S) (fun j => u (e.symm j)) η i = dysonL S u η (e.symm i) := by
  change η + (∑ j : κ, S (e.symm j) (e.symm i) * u (e.symm j)) = _
  rw [e.symm.sum_comp (fun j => S j (e.symm i) * u j)]
  rfl

def PositiveDysonSolution.reindex {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (e : ι ≃ κ) :
    PositiveDysonSolution (profileReindex e S) (fun i => q (e.symm i)) η where
  u i := D.u (e.symm i)
  v i := D.v (e.symm i)
  u_pos i := D.u_pos _
  v_pos i := D.v_pos _
  u_eq i := by rw [dysonG_profileReindex, dysonL_profileReindex]; exact D.u_eq _
  v_eq i := by rw [dysonG_profileReindex, dysonL_profileReindex]; exact D.v_eq _

theorem PositiveDysonSolution.reindex_potential {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (e : ι ≃ κ) :
    (D.reindex e).finitePotential = D.finitePotential := by
  have hd (i : κ) : (D.reindex e).denominator i = D.denominator (e.symm i) := by
    change q (e.symm i) + dysonG (profileReindex e S) (fun j => D.v (e.symm j)) η i *
      dysonL (profileReindex e S) (fun j => D.u (e.symm j)) η i = _
    rw [dysonG_profileReindex, dysonL_profileReindex]
    rfl
  have hs (i : κ) : (∑ j, profileReindex e S i j * (D.reindex e).v j) =
      ∑ j, S (e.symm i) j * D.v j := by
    change (∑ j : κ, S (e.symm i) (e.symm j) * D.v (e.symm j)) = _
    exact e.symm.sum_comp (fun j => S (e.symm i) j * D.v j)
  unfold PositiveDysonSolution.finitePotential
  simp only [hd, hs]
  exact e.symm.sum_comp (fun i => Real.log (D.denominator i) - D.u i * (∑ j, S i j * D.v j))

theorem finiteDysonPotential_profileReindex (e : ι ≃ κ) (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    finiteDysonPotential (profileReindex e S) (fun i => q (e.symm i)) (profileReindex_nonneg e hS)
      (fun i => hq _) hη = finiteDysonPotential S q hS hq hη := by
  let D := canonicalPositiveDysonSolution S q hS hq hη
  rw [finiteDysonPotential_eq _ _ _ _ hη (D.reindex e), D.reindex_potential]
  rfl

theorem permanent_reindex_equiv {R : Type*} [CommSemiring R] (e : ι ≃ κ) (M : Matrix ι ι R) :
    Matrix.permanent (Matrix.of fun i j : κ => M (e.symm i) (e.symm j)) = Matrix.permanent M := by
  unfold Matrix.permanent
  symm
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ (fun σ => ?_)
  refine Fintype.prod_equiv e _ _ (fun i => ?_)
  simp

end EllipticLaw.Section4
