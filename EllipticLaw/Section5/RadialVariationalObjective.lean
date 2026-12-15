module

public import EllipticLaw.Section5.RadialVariationalKernel
public import EllipticLaw.Section4.CanonicalDysonPotential
public import EllipticLaw.Section4.DysonMassBounds

/-! # The variational objective and its exact value at the Dyson point

This file establishes the value and lower boundedness of the objective. The
claim that the Dyson point is its global minimizer is a separate obligation.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def radialVariationalActivity (S : Profile ι) (η : ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  (η + ∑ j, S i j * Real.exp (θ j)) / Real.exp (θ i)

def radialVariationalObjective (S : Profile ι) (η q : ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ i, (radialVariationalKernel (radialVariationalActivity S η θ i) q + η * Real.exp (θ i))

theorem radialVariationalObjective_lower_bound (S : Profile ι) {η q : ℝ}
    (hη : 0 ≤ η) (hq : 0 < q) (θ : ι → ℝ) :
    (Fintype.card ι : ℝ) * Real.log q ≤ radialVariationalObjective S η q θ := by
  have hi (i : ι) : Real.log q ≤
      radialVariationalKernel (radialVariationalActivity S η θ i) q + η * Real.exp (θ i) :=
    (radialVariationalKernel_ge_log hq).trans (le_add_of_nonneg_right (mul_nonneg hη (Real.exp_pos _).le))
  simpa only [radialVariationalObjective, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

theorem radialVariationalActivity_at_dyson {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (hS : ∀ i j, 0 ≤ S i j)
    (hη : 0 < η) (hq : 0 < q) (i : ι) :
    radialVariationalActivity S η (fun j => Real.log (D.v j)) i = D.denominator i := by
  simp only [radialVariationalActivity, Real.exp_log (D.v_pos _)]
  exact D.g_div_v hS (fun _ => hq) hη i

theorem radialVariationalObjective_at_dyson {S : Profile ι} {η q : ℝ}
    (D : PositiveDysonSolution S (fun _ => q) η) (hS : ∀ i j, 0 ≤ S i j)
    (hη : 0 < η) (hq : 0 < q) :
    radialVariationalObjective S η q (fun j => Real.log (D.v j)) = D.finitePotential := by
  have hi (i : ι) : radialVariationalKernel (D.denominator i) q =
      Real.log (D.denominator i) - D.u i * dysonG S D.v η i := by
    have hd := D.denominator_pos hS (fun _ => hq) hη i
    have hg := dysonG_pos hS D.v_pos hη i
    have hl := dysonL_pos hS D.u_pos hη i
    have hlt : q < D.denominator i := lt_add_of_pos_right q (mul_pos hg hl)
    rw [radialVariationalKernel, if_neg (not_le.mpr hlt), D.u_g]
    unfold PositiveDysonSolution.denominator
    dsimp only
    field_simp
    <;> ring
  unfold radialVariationalObjective
  simp_rw [radialVariationalActivity_at_dyson D hS hη hq, hi, Real.exp_log (D.v_pos _)]
  have he (i : ι) : Real.log (D.denominator i) - D.u i * dysonG S D.v η i + η * D.v i =
      (Real.log (D.denominator i) - D.u i * (∑ j, S i j * D.v j)) + η * (D.v i - D.u i) := by
    unfold dysonG
    ring
  simp_rw [he]
  have hm : (∑ i, (D.v i - D.u i)) = 0 := by
    rw [Finset.sum_sub_distrib, ← D.equal_total_mass hη, sub_self]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm, mul_zero, add_zero]
  rfl

theorem radialVariationalObjective_inf_le_finitePotential (S : Profile ι) {η q : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hη : 0 < η) (hq : 0 < q) :
    (⨅ θ : ι → ℝ, radialVariationalObjective S η q θ) ≤
      finiteDysonPotential S (fun _ => q) hS (fun _ => hq.le) hη := by
  let D := canonicalPositiveDysonSolution S (fun _ => q) hS (fun _ => hq.le) hη
  have hb : BddBelow (Set.range (radialVariationalObjective S η q)) :=
    ⟨(Fintype.card ι : ℝ) * Real.log q, by
      rintro _ ⟨θ, rfl⟩
      exact radialVariationalObjective_lower_bound S hη.le hq θ⟩
  calc
    _ ≤ radialVariationalObjective S η q (fun j => Real.log (D.v j)) := ciInf_le hb _
    _ = _ := radialVariationalObjective_at_dyson D hS hη hq

end EllipticLaw.Section5
