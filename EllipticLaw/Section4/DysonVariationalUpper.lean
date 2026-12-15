module

public import EllipticLaw.Section4.PositiveDysonEquations

/-! # The finite log-sum and tangent estimates (4.12)--(4.15)

These statements take a solution of the displayed finite Dyson equations as
input. They do not assert existence or identification with an operator model.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositiveDysonSolution.row_log_sum {S x : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hη : 0 < η) (hx : AdmissibleEdgeProfile S x) (i : ι) :
    (∑ j, x i j * Real.log (S i j * D.v j / D.v i)) -
      (∑ j, x i j * Real.log (x i j)) + (∑ j, x i j) * Real.log (∑ j, x i j) ≤
        (∑ j, x i j) * Real.log (D.denominator i) := by
  apply supported_log_sum_upper (fun j => x i j) (fun j => S i j * D.v j / D.v i)
    (hx.nonneg i) (fun j => div_nonneg (mul_nonneg (hS i j) (D.v_pos j).le) (D.v_pos i).le)
    _ (D.denominator_pos hS hq hη i)
  · rw [← Finset.sum_div]
    calc
      _ ≤ dysonG S D.v η i / D.v i := by
        apply div_le_div_of_nonneg_right _ (D.v_pos i).le
        unfold dysonG
        linarith
      _ = _ := D.g_div_v hS hq hη i
  · intro j hj
    apply hx.supported i j
    have hm := (div_eq_zero_iff).mp hj |>.resolve_right (D.v_pos i).ne'
    exact (mul_eq_zero.mp hm).resolve_right (D.v_pos j).ne'

theorem scalar_monomer_entropy_upper {r q d : ℝ} (hr : r ≤ 1) (hq : 0 < q) (hd : 0 < d) :
    r * Real.log d + (1 - r) * (Real.log q - Real.log (1 - r)) - r ≤
      Real.log d - (d - q) / d := by
  have hh := entropyGap_nonneg (by linarith : 0 ≤ 1 - r) (div_pos hq hd)
  rw [entropyGap_log_identity (div_pos hq hd), Real.log_div hq.ne' hd.ne'] at hh
  have he : (d - q) / d = 1 - q / d := by field_simp <;> ring
  rw [he]
  nlinarith

theorem PositiveDysonSolution.variational_upper_corrected {S x : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hη : 0 < η) (hx : AdmissibleEdgeProfile S x) :
    edgeVariationalFunctional S q x ≤ D.finitePotential - η * ∑ i, D.u i := by
  let B : Profile ι := fun i j => S i j * D.v j / D.v i
  have hg : edgeVariationalFunctional S q x = edgeVariationalFunctional B q x := by
    unfold edgeVariationalFunctional
    rw [balanced_edge_log_gauge hx D.v D.v_pos]
  rw [hg, edgeVariationalFunctional_row_formula]
  have hrow (i : ι) :
      (∑ j, x i j * Real.log (B i j)) - (∑ j, x i j * Real.log (x i j)) +
        (∑ j, x i j) * Real.log (∑ j, x i j) +
        (1 - ∑ j, x i j) * (Real.log (q i) - Real.log (1 - ∑ j, x i j)) - ∑ j, x i j ≤
        Real.log (D.denominator i) - D.u i * (∑ j, S i j * D.v j) - η * D.u i := by
    have hl := D.row_log_sum hS hq hη hx i
    have hs := scalar_monomer_entropy_upper (hx.row_le_one i) (hq i) (D.denominator_pos hS hq hη i)
    have he : (D.denominator i - q i) / D.denominator i = D.u i * dysonG S D.v η i := by
      rw [D.u_g]
      simp only [PositiveDysonSolution.denominator, add_sub_cancel_left]
    rw [he] at hs
    unfold dysonG at hs
    change (∑ j, x i j * Real.log (B i j)) - (∑ j, x i j * Real.log (x i j)) +
      (∑ j, x i j) * Real.log (∑ j, x i j) ≤ (∑ j, x i j) * Real.log (D.denominator i) at hl
    nlinarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  simpa only [PositiveDysonSolution.finitePotential, Finset.sum_sub_distrib, Finset.mul_sum] using hh

theorem PositiveDysonSolution.variational_upper {S x : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hη : 0 < η) (hx : AdmissibleEdgeProfile S x) :
    edgeVariationalFunctional S q x ≤ D.finitePotential := by
  have hh := D.variational_upper_corrected hS hq hη hx
  have hn : 0 ≤ η * ∑ i, D.u i := mul_nonneg hη.le
    (Finset.sum_nonneg (fun i _ => (D.u_pos i).le))
  linarith

end EllipticLaw.Section4
