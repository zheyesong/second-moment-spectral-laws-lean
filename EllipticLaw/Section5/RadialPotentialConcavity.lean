module

public import EllipticLaw.Section5.RadialVariationalFormula

/-! # Concavity in the squared radius, the necessity mechanism in Theorem 5.3 -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem concaveOn_ciInf_of_bddBelow {I : Type*} [Nonempty I]
    {D : Set ℝ} (hD : Convex ℝ D) (f : I → ℝ → ℝ)
    (hf : ∀ i, ConcaveOn ℝ D (f i))
    (hb : ∀ x ∈ D, BddBelow (Set.range (fun i => f i x))) :
    ConcaveOn ℝ D (fun x => ⨅ i, f i x) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb' hab
  apply le_ciInf
  intro i
  exact (add_le_add (mul_le_mul_of_nonneg_left (ciInf_le (hb x hx) i) ha)
    (mul_le_mul_of_nonneg_left (ciInf_le (hb y hy) i) hb')).trans
      ((hf i).2 hx hy ha hb' hab)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem radialVariationalObjective_concave_squared_radius (S : Profile ι) (η : ℝ) (θ : ι → ℝ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun q => radialVariationalObjective S η q θ) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hi (i : ι) :
      a * (radialVariationalKernel (radialVariationalActivity S η θ i) x + η * Real.exp (θ i)) +
      b * (radialVariationalKernel (radialVariationalActivity S η θ i) y + η * Real.exp (θ i)) ≤
      radialVariationalKernel (radialVariationalActivity S η θ i) (a * x + b * y) + η * Real.exp (θ i) := by
    have hh := (radialVariationalKernel_concave (radialVariationalActivity S η θ i)).2 hx hy ha hb hab
    change a * radialVariationalKernel (radialVariationalActivity S η θ i) x +
      b * radialVariationalKernel (radialVariationalActivity S η θ i) y ≤
      radialVariationalKernel (radialVariationalActivity S η θ i) (a * x + b * y) at hh
    linear_combination hh + η * Real.exp (θ i) * hab
  simpa only [radialVariationalObjective, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

def radialVariationalInfimum (S : Profile ι) (η q : ℝ) : ℝ :=
  ⨅ θ : ι → ℝ, radialVariationalObjective S η q θ

theorem radialVariationalInfimum_lower_bound (S : Profile ι) {η q : ℝ}
    (hη : 0 ≤ η) (hq : 0 < q) :
    (Fintype.card ι : ℝ) * Real.log q ≤ radialVariationalInfimum S η q :=
  le_ciInf (fun θ => radialVariationalObjective_lower_bound S hη hq θ)

theorem radialVariationalInfimum_concave_squared_radius (S : Profile ι) {η : ℝ} (hη : 0 ≤ η) :
    ConcaveOn ℝ (Set.Ioi 0) (radialVariationalInfimum S η) := by
  apply concaveOn_ciInf_of_bddBelow (convex_Ioi 0) (fun θ q => radialVariationalObjective S η q θ)
    (radialVariationalObjective_concave_squared_radius S η)
  intro q hq
  refine ⟨(Fintype.card ι : ℝ) * Real.log q, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact radialVariationalObjective_lower_bound S hη hq θ

def zeroHeightRadialVariationalInfimum (S : Profile ι) (q : ℝ) : ℝ :=
  ⨅ t : ℝ, radialVariationalInfimum S (Real.exp (-t)) q

theorem zeroHeightRadialVariationalInfimum_concave (S : Profile ι) :
    ConcaveOn ℝ (Set.Ioi 0) (zeroHeightRadialVariationalInfimum S) := by
  apply concaveOn_ciInf_of_bddBelow (convex_Ioi 0)
    (fun t q => radialVariationalInfimum S (Real.exp (-t)) q)
    (fun t => radialVariationalInfimum_concave_squared_radius S (Real.exp_pos _).le)
  intro q hq
  refine ⟨(Fintype.card ι : ℝ) * Real.log q, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact radialVariationalInfimum_lower_bound S (Real.exp_pos _).le hq

theorem zeroHeightRadialVariationalInfimum_eq_dyson (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) {q : ℝ} (hq : 0 < q) :
    zeroHeightRadialVariationalInfimum S q = zeroHeightDysonPotential S (fun _ => q) hS (fun _ => hq) := by
  unfold zeroHeightRadialVariationalInfimum radialVariationalInfimum
  simp_rw [← lemma54_finite_dyson_variational_formula S hS (Real.exp_pos _) hq]
  rfl

end EllipticLaw.Section5
