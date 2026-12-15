module

public import EllipticLaw.Section4.DysonSmoothLogMap

/-! # A smooth local branch through every constructed positive Dyson solution -/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise
open Filter Topology

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem PositiveDysonSolution.exists_smooth_log_branch {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) :
    ∃ ψ : DysonRawParameters ι → (Bool × ι → ℝ), ContDiffAt ℝ 1 ψ (S, q, η) ∧
      ψ (S, q, η) = D.logCoordinates ∧
      ∀ᶠ p in nhds (S, q, η), rawDysonLogMap p (ψ p) = ψ p := by
  apply exists_smooth_local_fixed_point
    (fun z : DysonRawParameters ι × (Bool × ι → ℝ) => rawDysonLogMap z.1 z.2)
    (S, q, η) D.logCoordinates
    (rawDysonLogMap_contDiffAt S q hS hq hη D.logCoordinates)
    (D.logCoordinates_fixed hS hq hη)
    (D.logMap_derivative_norm_lt_one hS hq hη)

theorem PositiveDysonSolution.exists_smooth_canonical_branch {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) :
    ∃ ψ : DysonRawParameters ι → (Bool × ι → ℝ), ContDiffAt ℝ 1 ψ (S, q, η) ∧
      ψ (S, q, η) = D.logCoordinates ∧ ∀ᶠ p in nhds (S, q, η),
        ∀ (hSp : ∀ i j, 0 ≤ p.1 i j) (hqp : ∀ i, 0 ≤ p.2.1 i) (hηp : 0 < p.2.2),
          ψ p = (canonicalPositiveDysonSolution p.1 p.2.1 hSp hqp hηp).logCoordinates := by
  obtain ⟨ψ, hψ, hself, hfixed⟩ := D.exists_smooth_log_branch hS hq hη
  refine ⟨ψ, hψ, hself, ?_⟩
  filter_upwards [hfixed] with p hp
  intro hSp hqp hηp
  have hbox : ψ p ∈ dysonLogBoxSet ι p.2.2 := by
    rw [← hp]
    exact dysonLogMap_mem p.1 p.2.1 hSp hqp hηp (ψ p)
  let E := canonicalPositiveDysonSolution p.1 p.2.1 hSp hqp hηp
  exact dysonLogMap_fixedPoint_unique p.1 p.2.1 hSp hqp hηp hbox
    (E.logCoordinates_mem hSp hqp hηp) hp (E.logCoordinates_fixed hSp hqp hηp)

theorem canonicalDysonLogs_contDiffAt_path {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X → Profile ι) (q : X → ι → ℝ) (η : X → ℝ)
    (hS0 : ∀ t i j, 0 ≤ S t i j) (hq0 : ∀ t i, 0 ≤ q t i) (hη0 : ∀ t, 0 < η t)
    {t : X} (hS : ContDiffAt ℝ 1 S t) (hq : ContDiffAt ℝ 1 q t) (hη : ContDiffAt ℝ 1 η t) :
    ContDiffAt ℝ 1 (fun x =>
      (canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).logCoordinates) t := by
  let D := canonicalPositiveDysonSolution (S t) (q t) (hS0 t) (hq0 t) (hη0 t)
  obtain ⟨ψ, hψ, _, hbranch⟩ := D.exists_smooth_canonical_branch (hS0 t) (hq0 t) (hη0 t)
  let p : X → DysonRawParameters ι := fun x => (S x, q x, η x)
  have hp : ContDiffAt ℝ 1 p t := hS.prodMk (hq.prodMk hη)
  have hcomp : ContDiffAt ℝ 1 (fun x => ψ (p x)) t := hψ.comp t hp
  have he : (fun x =>
      (canonicalPositiveDysonSolution (S x) (q x) (hS0 x) (hq0 x) (hη0 x)).logCoordinates) =ᶠ[nhds t]
      (fun x => ψ (p x)) := by
    filter_upwards [hp.continuousAt.tendsto.eventually hbranch] with x hx
    exact (hx (hS0 x) (hq0 x) (hη0 x)).symm
  exact hcomp.congr_of_eventuallyEq he

end EllipticLaw.Section4
