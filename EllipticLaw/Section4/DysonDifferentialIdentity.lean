module

public import EllipticLaw.Section4.DysonMassBounds

/-! # Exact cancellation of implicit derivatives in the finite Dyson potential -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositiveDysonSolution.log_differential_row {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) (dq dg dl : ℝ) :
    (dq + dg * dysonL S D.u η i + dysonG S D.v η i * dl) / D.denominator i =
      dq / D.denominator i + D.u i * dg + D.v i * dl := by
  rw [D.u_eq i, D.v_eq i]
  change (dq + dg * dysonL S D.u η i + dysonG S D.v η i * dl) / D.denominator i =
    dq / D.denominator i + (dysonL S D.u η i / D.denominator i) * dg +
      (dysonG S D.v η i / D.denominator i) * dl
  ring

theorem PositiveDysonSolution.differential_identity {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (T : Profile ι) (dq du dv : ι → ℝ) (dη : ℝ) :
    (∑ i, ((dq i +
      (dη + (∑ j, T i j * D.v j) + (∑ j, S i j * dv j)) * dysonL S D.u η i +
      dysonG S D.v η i * (dη + (∑ j, T j i * D.u j) + (∑ j, S j i * du j))) / D.denominator i -
      du i * (∑ j, S i j * D.v j) -
      D.u i * ((∑ j, T i j * D.v j) + (∑ j, S i j * dv j)))) =
      (∑ i, dq i / D.denominator i) +
      (∑ i, ∑ j, D.u i * D.v j * T i j) + dη * ∑ i, (D.u i + D.v i) := by
  simp_rw [D.log_differential_row]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← profile_bilinear_transpose T D.u D.v, ← profile_bilinear_transpose S du D.v]
  have he : (∑ i, D.u i * (∑ j, T i j * D.v j)) = ∑ i, ∑ j, D.u i * D.v j * T i j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  simp only [← Finset.sum_mul, Finset.sum_add_distrib]
  ring

end EllipticLaw.Section4
