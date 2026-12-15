module

public import EllipticLaw.Section5.RadialObjectiveDerivatives

/-! # Cancellation of every directional derivative at the positive Dyson point -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dyson_radial_gradient_sum_zero {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (h : ι → ℝ) :
    (∑ i, (D.u i * (∑ j, S i j * D.v j * h j) - D.fullMass i * h i + η * D.v i * h i)) = 0 := by
  have hB : (∑ i, D.u i * (∑ j, S i j * D.v j * h j)) =
      ∑ j, (∑ i, D.rawEdge i j) * h j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    unfold PositiveDysonSolution.rawEdge
    ring
  have hc (j : ι) : (∑ i, D.rawEdge i j) = D.fullMass j - η * D.v j := by
    linarith [D.rawEdge_column j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hB]
  simp_rw [hc, sub_mul, Finset.sum_sub_distrib]
  ring

theorem radialObjective_summand_hasDerivAt {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (hS : ∀ i j, 0 ≤ S i j)
    (hη : 0 < η) (hq : 0 < q) (h : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ =>
      radialVariationalKernel (radialVariationalActivity S η (fun j => Real.log (D.v j) + t * h j) i) q +
        η * Real.exp (Real.log (D.v i) + t * h i))
      (D.u i * (∑ j, S i j * D.v j * h j) - D.fullMass i * h i + η * D.v i * h i) 0 := by
  have ha := radialVariationalActivity_hasDerivAt_log_line S η D.v h D.v_pos i
  have hk : HasDerivAt (fun x => radialVariationalKernel x q) (D.u i * D.v i)
      (radialVariationalActivity S η (fun j => Real.log (D.v j) + 0 * h j) i) := by
    simpa only [zero_mul, add_zero, radialVariationalActivity_at_dyson D hS hη hq i] using
      radialVariationalKernel_at_dyson_hasDerivAt D hS hη hq i
  have hh := (hk.comp 0 ha).add ((log_coordinate_exp_hasDerivAt D.v h D.v_pos i).const_mul η)
  convert hh using 1
  · rfl
  · unfold PositiveDysonSolution.fullMass
    field_simp [(D.v_pos i).ne']
    <;> ring

theorem radialVariationalObjective_stationary {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (hS : ∀ i j, 0 ≤ S i j)
    (hη : 0 < η) (hq : 0 < q) (h : ι → ℝ) :
    HasDerivAt (fun t : ℝ => radialVariationalObjective S η q
      (fun j => Real.log (D.v j) + t * h j)) 0 0 := by
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => radialObjective_summand_hasDerivAt D hS hη hq h i)
  rw [dyson_radial_gradient_sum_zero] at hh
  exact hh

end EllipticLaw.Section5
