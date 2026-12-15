module

public import EllipticLaw.Section4.DysonRawTrial

/-! # An exact entropy identity for unbalanced positive-height Dyson trials -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rawEdgeFunctional (S : Profile ι) (q : ι → ℝ) (x : Profile ι) (r : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, x i j * Real.log (S i j)) - (∑ i, ∑ j, x i j * Real.log (x i j)) +
    (∑ i, (r i * Real.log (r i) + (1 - r i) * (Real.log (q i) - Real.log (1 - r i)))) -
      ∑ i, ∑ j, x i j

theorem rawEdgeFunctional_eq_edge (S x : Profile ι) (q : ι → ℝ) :
    rawEdgeFunctional S q x (fun i => ∑ j, x i j) = edgeVariationalFunctional S q x := by
  rw [edgeVariationalFunctional_row_formula]
  simp only [rawEdgeFunctional, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem PositiveDysonSolution.rawEdge_row_sum_eq {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι) :
    (∑ j, D.rawEdge i j) = D.u i * (∑ j, S i j * D.v j) := by
  simp only [PositiveDysonSolution.rawEdge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem PositiveDysonSolution.fullMass_log_identity {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hη : 0 < η) (i : ι) :
    D.fullMass i * Real.log (D.fullMass i) + (1 - D.fullMass i) *
      (Real.log (q i) - Real.log (1 - D.fullMass i)) =
      Real.log (D.denominator i) + D.fullMass i * Real.log (D.u i) + D.fullMass i * Real.log (D.v i) := by
  have hLog : Real.log (D.fullMass i) = Real.log (D.u i) + Real.log (D.v i) + Real.log (D.denominator i) := by
    rw [D.fullMass_eq_product, Real.log_mul (mul_ne_zero (D.u_pos i).ne' (D.v_pos i).ne')
      (D.denominator_pos hS hq hη i).ne', Real.log_mul (D.u_pos i).ne' (D.v_pos i).ne']
  have hMon : Real.log (1 - D.fullMass i) = Real.log (q i) - Real.log (D.denominator i) := by
    rw [D.monomer_eq hS (fun j => (hq j).le) hη,
      Real.log_div (hq i).ne' (D.denominator_pos hS hq hη i).ne']
  rw [hLog, hMon]
  ring

theorem PositiveDysonSolution.rawEdge_log_identity {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i j : ι) :
    D.rawEdge i j * Real.log (S i j) - D.rawEdge i j * Real.log (D.rawEdge i j) =
      -(D.rawEdge i j * Real.log (D.u i)) - D.rawEdge i j * Real.log (D.v j) := by
  by_cases hs : S i j = 0
  · simp only [D.rawEdge_supported i j hs, zero_mul, sub_self, neg_zero, sub_zero]
  · have hx : Real.log (D.rawEdge i j) = Real.log (S i j) + Real.log (D.u i) + Real.log (D.v j) := by
      rw [PositiveDysonSolution.rawEdge,
        Real.log_mul (mul_ne_zero hs (D.u_pos i).ne') (D.v_pos j).ne', Real.log_mul hs (D.u_pos i).ne']
    rw [hx]
    ring

theorem PositiveDysonSolution.raw_entropy_identity {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hη : 0 < η) :
    rawEdgeFunctional S q D.rawEdge D.fullMass = D.finitePotential +
      η * (∑ i, D.u i * Real.log (D.u i)) + η * (∑ i, D.v i * Real.log (D.v i)) := by
  have hu : (∑ i, ∑ j, D.rawEdge i j * Real.log (D.u i)) =
      ∑ i, (∑ j, D.rawEdge i j) * Real.log (D.u i) := by simp only [Finset.sum_mul]
  have hv : (∑ i, ∑ j, D.rawEdge i j * Real.log (D.v j)) =
      ∑ i, (∑ j, D.rawEdge j i) * Real.log (D.v i) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have hEnergy : (∑ i, ∑ j, D.rawEdge i j * Real.log (S i j)) -
      (∑ i, ∑ j, D.rawEdge i j * Real.log (D.rawEdge i j)) =
      -(∑ i, (∑ j, D.rawEdge i j) * Real.log (D.u i)) -
        ∑ i, (∑ j, D.rawEdge j i) * Real.log (D.v i) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => D.rawEdge_log_identity i j))
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at he
    rwa [hu, hv] at he
  have hEach (i : ι) :
      (D.fullMass i * Real.log (D.fullMass i) + (1 - D.fullMass i) *
        (Real.log (q i) - Real.log (1 - D.fullMass i))) -
      (∑ j, D.rawEdge i j) * Real.log (D.u i) - (∑ j, D.rawEdge j i) * Real.log (D.v i) =
        Real.log (D.denominator i) + η * (D.u i * Real.log (D.u i)) + η * (D.v i * Real.log (D.v i)) := by
    rw [D.fullMass_log_identity hS hq hη i]
    have hr := D.rawEdge_row i
    have hc := D.rawEdge_column i
    calc
      _ = Real.log (D.denominator i) + (D.fullMass i - ∑ j, D.rawEdge i j) * Real.log (D.u i) +
          (D.fullMass i - ∑ j, D.rawEdge j i) * Real.log (D.v i) := by ring
      _ = _ := by
        rw [show D.fullMass i - (∑ j, D.rawEdge i j) = η * D.u i by linarith [hr],
          show D.fullMass i - (∑ j, D.rawEdge j i) = η * D.v i by linarith [hc]]
        ring
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hEach i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hPotential : D.finitePotential = (∑ i, Real.log (D.denominator i)) - ∑ i, ∑ j, D.rawEdge i j := by
    simp only [PositiveDysonSolution.finitePotential, Finset.sum_sub_distrib, D.rawEdge_row_sum_eq]
  unfold rawEdgeFunctional
  rw [hEnergy, hPotential]
  simp only [Finset.sum_add_distrib]
  linarith

end EllipticLaw.Section4
