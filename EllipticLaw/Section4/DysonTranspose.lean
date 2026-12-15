module

public import EllipticLaw.Section4.DysonMassBounds
public import EllipticLaw.Section4.CanonicalDysonPotential

/-! # Transposition and column mass bounds for the finite Dyson solution -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PositiveDysonSolution.transpose {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) : PositiveDysonSolution S.transpose q η where
  u := D.v
  v := D.u
  u_pos := D.v_pos
  v_pos := D.u_pos
  u_eq := fun i => by simpa only [dysonG, dysonL, Matrix.transpose_apply, mul_comm] using D.v_eq i
  v_eq := fun i => by simpa only [dysonG, dysonL, Matrix.transpose_apply, mul_comm] using D.u_eq i

theorem PositiveDysonSolution.transpose_potential {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) : D.transpose.finitePotential = D.finitePotential := by
  have hd (i : ι) : D.transpose.denominator i = D.denominator i := by
    change q i + dysonL S D.u η i * dysonG S D.v η i = _
    unfold PositiveDysonSolution.denominator
    ring
  simp only [PositiveDysonSolution.finitePotential, Finset.sum_sub_distrib, hd]
  congr 1
  exact (profile_bilinear_transpose S D.u D.v).symm

theorem finiteDysonPotential_transpose (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    finiteDysonPotential S.transpose q (fun i j => hS j i) hq hη = finiteDysonPotential S q hS hq hη := by
  let D := canonicalPositiveDysonSolution S q hS hq hη
  rw [finiteDysonPotential_eq _ _ _ _ hη D.transpose, D.transpose_potential]
  rfl

theorem PositiveDysonSolution.edge_column_mass_le_one {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (i : ι) : (∑ j, S j i * D.u j * D.v i) ≤ 1 := by
  have hh := D.transpose.edge_row_mass_le_one (fun i j => hS j i) hq hη i
  have he : (∑ j, S.transpose i j * D.transpose.u i * D.transpose.v j) =
      ∑ j, S j i * D.u j * D.v i := by
    apply Finset.sum_congr rfl
    intro j _
    change S j i * D.v i * D.u j = _
    ring
  rw [he] at hh
  exact hh

end EllipticLaw.Section4
