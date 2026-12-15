module

public import EllipticLaw.Section4.DysonTranspose

/-! # Bounding the derivative along variance rescaling by row and column masses -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dysonRescalingRate {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (r c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (r i + c j) * S i j * D.u i * D.v j

theorem dysonRescalingRate_row_column {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (r c : ι → ℝ) :
    dysonRescalingRate D r c =
      (∑ i, r i * (∑ j, S i j * D.u i * D.v j)) +
      ∑ j, c j * (∑ i, S i j * D.u i * D.v j) := by
  have ht (i j : ι) : (r i + c j) * S i j * D.u i * D.v j =
      r i * (S i j * D.u i * D.v j) + c j * (S i j * D.u i * D.v j) := by ring
  unfold dysonRescalingRate
  simp_rw [ht, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => c j * (S i j * D.u i * D.v j))]
  simp only [Finset.mul_sum]

theorem dysonRescalingRate_bounds {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i)
    (hη : 0 < η) (r c : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ dysonRescalingRate D r c ∧ dysonRescalingRate D r c ≤ rescalingTotal r c := by
  refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (hr i) (hc j)) (hS i j)) (D.u_pos i).le) (D.v_pos j).le)), ?_⟩
  rw [dysonRescalingRate_row_column]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (D.edge_row_mass_le_one hS hq hη i) (hr i)
  · apply Finset.sum_le_sum
    intro j _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (D.edge_column_mass_le_one hS hq hη j) (hc j)

end EllipticLaw.Section4
