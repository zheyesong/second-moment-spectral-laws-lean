module

public import EllipticLaw.Section4.DysonParameterContinuity
public import EllipticLaw.Section4.CanonicalDysonPotential

/-! # Joint continuity of the finite positive-height Dyson potential -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def DysonParameterSpace.potential (p : DysonParameterSpace ι) : ℝ := p.solution.finitePotential

theorem dysonParameter_g_continuous (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => dysonG p.profile p.solution.v p.height i) :=
  dysonParameter_height_continuous.add (continuous_finset_sum _ (fun j _ =>
    (dysonParameter_entry_continuous i j).mul (dysonParameter_v_continuous j)))

theorem dysonParameter_l_continuous (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => dysonL p.profile p.solution.u p.height i) :=
  dysonParameter_height_continuous.add (continuous_finset_sum _ (fun j _ =>
    (dysonParameter_entry_continuous j i).mul (dysonParameter_u_continuous j)))

theorem dysonParameter_denominator_continuous (i : ι) :
    Continuous (fun p : DysonParameterSpace ι => p.solution.denominator i) :=
  (dysonParameter_activity_entry_continuous i).add ((dysonParameter_g_continuous i).mul (dysonParameter_l_continuous i))

theorem dysonParameter_potential_continuous : Continuous (DysonParameterSpace.potential (ι := ι)) := by
  apply continuous_finset_sum
  intro i _
  exact ((dysonParameter_denominator_continuous i).log (fun p =>
    (p.solution.denominator_pos_nonneg p.profile_nonneg p.activities_nonneg p.height_pos i).ne')).sub
      ((dysonParameter_u_continuous i).mul (continuous_finset_sum _ (fun j _ =>
        (dysonParameter_entry_continuous i j).mul (dysonParameter_v_continuous j))))

theorem finiteDysonPotential_continuous_path {X : Type*} [TopologicalSpace X]
    (S : X → Profile ι) (q : X → ι → ℝ) (η : X → ℝ)
    (hS : Continuous S) (hq : Continuous q) (hη : Continuous η)
    (hS0 : ∀ t i j, 0 ≤ S t i j) (hq0 : ∀ t i, 0 ≤ q t i) (hη0 : ∀ t, 0 < η t) :
    Continuous (fun t => finiteDysonPotential (S t) (q t) (hS0 t) (hq0 t) (hη0 t)) := by
  let p : X → DysonParameterSpace ι := fun t => ⟨(S t, q t, η t), hS0 t, hq0 t, hη0 t⟩
  have hp : Continuous p := (hS.prodMk (hq.prodMk hη)).subtype_mk _
  exact dysonParameter_potential_continuous.comp hp

end EllipticLaw.Section4
