module

public import EllipticLaw.Section4.PositiveDysonUniqueness
public import EllipticLaw.Section4.GeneralDysonComparison

/-! # The constructed finite Dyson potential and the uniform permanent upper bound

This is the finite expression from the Dyson solution. Equality with the
operator-theoretic Brown potential is not asserted here.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteDysonPotential (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) : ℝ :=
  (canonicalPositiveDysonSolution S q hS hq hη).finitePotential

theorem finiteDysonPotential_eq (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) (D : PositiveDysonSolution S q η) :
    finiteDysonPotential S q hS hq hη = D.finitePotential := by
  rw [finiteDysonPotential, (canonicalPositiveDysonSolution S q hS hq hη).unique D hS hq hη]

theorem finiteDysonPotential_variational_upper {S x : Profile ι} {q : ι → ℝ} {η : ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hη : 0 < η)
    (hx : AdmissibleEdgeProfile S x) :
    edgeVariationalFunctional S q x ≤ finiteDysonPotential S q hS (fun i => (hq i).le) hη :=
  (canonicalPositiveDysonSolution S q hS (fun i => (hq i).le) hη).variational_upper hS hq hη hx

theorem finiteDysonPotential_ge_log_activities (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {η : ℝ} (hη : 0 < η) :
    (∑ i, Real.log (q i)) ≤ finiteDysonPotential S q hS (fun i => (hq i).le) hη := by
  have hh := finiteDysonPotential_variational_upper hS hq hη (AdmissibleEdgeProfile.zero S)
  simpa only [edgeVariationalFunctional_zero] using hh

theorem uniform_log_permanent_finiteDyson_upper (S : GeneralProfileSequence)
    (hS : VanishingMaxEntry S) (hlog : HasBoundedLogRowAverage S)
    {q₀ ε : ℝ} (hq₀ : 0 < q₀) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (q : Fin (n + 1) → ℝ) (hq : ∀ i, q₀ ≤ q i)
      (η : ℝ) (hη : 0 < η),
      (Real.log (Matrix.permanent (activityMatrix (S.S n) q)) -
        finiteDysonPotential (S.S n) q (S.nonneg n) (fun i => (hq₀.trans_le (hq i)).le) hη) /
        (n + 1 : ℝ) ≤ ε := by
  filter_upwards [uniform_log_permanent_dyson_excess S hS hlog hq₀ hε] with n hn
  intro q hq η hη
  exact hn q hq η hη (canonicalPositiveDysonSolution (S.S n) q (S.nonneg n)
    (fun i => (hq₀.trans_le (hq i)).le) hη)

end EllipticLaw.Section4
