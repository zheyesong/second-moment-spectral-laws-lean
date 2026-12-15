module

public import EllipticLaw.Section4.DysonHeightStability

/-! # The finite zero-height Dyson limit for strictly positive activities

The real limit is constructed from the finite positive-height solution. This
does not by itself give an operator-theoretic Brown-potential identification.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logHeightDysonPotential (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) (t : ℝ) : ℝ := finiteDysonPotential S q hS hq (Real.exp_pos (-t))

def zeroHeightDysonPotential (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 < q i) : ℝ := ⨅ t : ℝ, logHeightDysonPotential S q hS (fun i => (hq i).le) t

theorem logHeightDysonPotential_antitone (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 ≤ q i) : Antitone (logHeightDysonPotential S q hS hq) := by
  intro a b hab
  exact sub_nonneg.mp ((finiteDysonPotential_height_bounds S q hS hq (Real.exp_pos (-b))
    (Real.exp_le_exp.mpr (neg_le_neg hab))).1)

theorem logHeightDysonPotential_bddBelow (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 < q i) : BddBelow (Set.range (logHeightDysonPotential S q hS (fun i => (hq i).le))) := by
  refine ⟨∑ i, Real.log (q i), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact finiteDysonPotential_ge_log_activities S q hS hq (Real.exp_pos (-t))

theorem logHeightDysonPotential_tendsto (S : Profile ι) (q : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hq : ∀ i, 0 < q i) :
    Tendsto (logHeightDysonPotential S q hS (fun i => (hq i).le)) atTop
      (nhds (zeroHeightDysonPotential S q hS hq)) :=
  tendsto_atTop_ciInf (logHeightDysonPotential_antitone S q hS (fun i => (hq i).le))
    (logHeightDysonPotential_bddBelow S q hS hq)

theorem zeroHeightDysonPotential_ge_log_activities (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    (∑ i, Real.log (q i)) ≤ zeroHeightDysonPotential S q hS hq := by
  apply le_ciInf
  intro t
  exact finiteDysonPotential_ge_log_activities S q hS hq (Real.exp_pos (-t))

theorem zeroHeightDysonPotential_le_regularized (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) {η : ℝ} (hη : 0 < η) :
    zeroHeightDysonPotential S q hS hq ≤ finiteDysonPotential S q hS (fun i => (hq i).le) hη := by
  have hh := ciInf_le (logHeightDysonPotential_bddBelow S q hS hq) (-Real.log η)
  change zeroHeightDysonPotential S q hS hq ≤
    logHeightDysonPotential S q hS (fun i => (hq i).le) (-Real.log η) at hh
  simpa only [logHeightDysonPotential, neg_neg, Real.exp_log hη] using! hh

theorem finiteDysonPotential_tendsto_zeroHeight (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hlim : Tendsto η atTop (nhds 0)) :
    Tendsto (fun n => finiteDysonPotential S q hS (fun i => (hq i).le) (hη n)) atTop
      (nhds (zeroHeightDysonPotential S q hS hq)) := by
  have hlog : Tendsto (fun n => -Real.log (η n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have he : ∀ᶠ n in atTop, η n < Real.exp (-b) := hlim.eventually (gt_mem_nhds (Real.exp_pos (-b)))
    filter_upwards [he] with n hn
    have hh := Real.log_lt_log (hη n) hn
    rw [Real.log_exp] at hh
    linarith
  have hh := (logHeightDysonPotential_tendsto S q hS hq).comp hlog
  change Tendsto (fun n => logHeightDysonPotential S q hS (fun i => (hq i).le) (-Real.log (η n)))
    atTop (nhds (zeroHeightDysonPotential S q hS hq)) at hh
  simpa only [logHeightDysonPotential, neg_neg, Real.exp_log (hη _)] using! hh

theorem zeroHeightDysonPotential_variational_upper {S x : Profile ι} {q : ι → ℝ}
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hx : AdmissibleEdgeProfile S x) :
    edgeVariationalFunctional S q x ≤ zeroHeightDysonPotential S q hS hq := by
  apply le_ciInf
  intro t
  exact finiteDysonPotential_variational_upper hS hq (Real.exp_pos (-t)) hx

end EllipticLaw.Section4
