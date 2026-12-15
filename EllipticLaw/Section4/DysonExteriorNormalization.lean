module

public import EllipticLaw.Section4.LogActivityConvexity

/-! # Exact exterior normalization of the finite zero-height Dyson potential -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem edgeVariationalFunctional_le_log_of_row_bound {S x : Profile ι}
    (hx : AdmissibleEdgeProfile S x) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hRows : ∀ i, (∑ j, S i j) ≤ q i) :
    edgeVariationalFunctional S q x ≤ ∑ i, Real.log (q i) := by
  rw [edgeVariationalFunctional_row_formula]
  apply Finset.sum_le_sum
  intro i _
  have hLog := supported_log_sum_upper (x i) (S i) (hx.nonneg i) (hS i) (hx.supported i) (hq i) (hRows i)
  have hMon := scalar_monomer_entropy_upper (hx.row_le_one i) (hq i) (hq i)
  simp only [sub_self, zero_div, sub_zero] at hMon
  linarith

theorem zeroHeightDysonPotential_eq_log_of_row_bound (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hRows : ∀ i, (∑ j, S i j) ≤ q i) :
    zeroHeightDysonPotential S q hS hq = ∑ i, Real.log (q i) := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
    rw [← he]
    exact edgeVariationalFunctional_le_log_of_row_bound hx q hS hq hRows
  · exact zeroHeightDysonPotential_ge_log_activities S q hS hq

theorem logActivityDysonPotential_eq_sum_of_row_bound (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (a : ι → ℝ) (hRows : ∀ i, (∑ j, S i j) ≤ Real.exp (a i)) :
    logActivityDysonPotential S hS a = ∑ i, a i := by
  unfold logActivityDysonPotential
  rw [zeroHeightDysonPotential_eq_log_of_row_bound S (fun i => Real.exp (a i)) hS
    (fun i => Real.exp_pos _) hRows]
  simp only [Real.log_exp]

theorem zeroHeightDysonPotential_radial_exterior (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (t : ℝ) (hRows : ∀ i, (∑ j, S i j) ≤ Real.exp t) :
    zeroHeightDysonPotential S (fun _ => Real.exp t) hS (fun _ => Real.exp_pos _) = (Fintype.card ι : ℝ) * t := by
  rw [zeroHeightDysonPotential_eq_log_of_row_bound S (fun _ => Real.exp t) hS (fun _ => Real.exp_pos _) hRows]
  simp only [Real.log_exp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end EllipticLaw.Section4
