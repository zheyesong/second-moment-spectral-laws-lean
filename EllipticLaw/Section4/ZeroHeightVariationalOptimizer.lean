module

public import EllipticLaw.Section4.DysonRawLimit

/-! # A zero-height variational optimizer without irreducible-block Green limits

The compact raw-trial argument uses only the positive-height Dyson equations,
a scaled entropy bound and the already constructed scalar potential limit.
For x_ij = S_ij*u_i*v_j and R_i = u_i*g_i = v_i*l_i, the pair (x,R)
lies in a fixed compact box. Its continuous raw energy satisfies
  F(x,R) = D_eta + eta*sum(u*log u) + eta*sum(v*log v).
A scalar entropy bound forces eta*u and eta*v to vanish. Thus any compact
raw limit is balanced. Since t*log t >= -1, its edge energy is at least D_0;
the already proved variational upper bound gives equality.

This does not identify an operator Brown measure or assume a permanent inequality.
-/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dyson_raw_limit_optimal (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hZero : Tendsto η atTop (nhds 0))
    (D : (n : ℕ) → PositiveDysonSolution S q (η n))
    (x : Profile ι) (r : ι → ℝ)
    (hLimit : Tendsto (fun n => ((D n).rawEdge, (D n).fullMass)) atTop (nhds (x, r))) :
    AdmissibleEdgeProfile S x ∧ edgeVariationalFunctional S q x = zeroHeightDysonPotential S q hS hq := by
  have hAdmissible := dyson_raw_limit_admissible S q hS hq η hη hZero D x r hLimit
  have hMap : Tendsto (fun p : Profile ι × (ι → ℝ) => rawEdgeFunctional S q p.1 p.2)
      (nhds (x, r)) (nhds (rawEdgeFunctional S q x r)) :=
    (rawEdgeFunctional_continuous S q).tendsto (x, r)
  have hRaw := hMap.comp hLimit
  change Tendsto (fun n => rawEdgeFunctional S q (D n).rawEdge (D n).fullMass)
    atTop (nhds (rawEdgeFunctional S q x r)) at hRaw
  rw [hAdmissible.2, rawEdgeFunctional_eq_edge] at hRaw
  have hCanon := finiteDysonPotential_tendsto_zeroHeight S q hS hq η hη hZero
  have hPotential : Tendsto (fun n => (D n).finitePotential) atTop
      (nhds (zeroHeightDysonPotential S q hS hq)) := by
    apply hCanon.congr'
    exact Eventually.of_forall (fun n => finiteDysonPotential_eq S q hS (fun i => (hq i).le) (hη n) (D n))
  have hError : Tendsto (fun n => η n * (2 * (Fintype.card ι : ℝ))) atTop (nhds 0) := by
    simpa only [zero_mul] using! hZero.mul_const (2 * (Fintype.card ι : ℝ))
  have hUpper : Tendsto (fun n => rawEdgeFunctional S q (D n).rawEdge (D n).fullMass +
      η n * (2 * (Fintype.card ι : ℝ))) atTop (nhds (edgeVariationalFunctional S q x)) := by
    simpa only [add_zero] using! hRaw.add hError
  have hLower := le_of_tendsto_of_tendsto' hPotential hUpper
    (fun n => (D n).finitePotential_le_raw_entropy hS hq (hη n))
  exact ⟨hAdmissible.1, le_antisymm (zeroHeightDysonPotential_variational_upper hS hq hAdmissible.1) hLower⟩

theorem exists_zeroHeightDyson_variational_optimizer (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    ∃ x : Profile ι, AdmissibleEdgeProfile S x ∧
      edgeVariationalFunctional S q x = zeroHeightDysonPotential S q hS hq := by
  letI : FirstCountableTopology (Profile ι) := inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  let η := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)
  have hη (n : ℕ) : 0 < η n := by dsimp only [η]; positivity
  have hZero : Tendsto η atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D := fun n : ℕ => canonicalPositiveDysonSolution S q hS (fun i => (hq i).le) (hη n)
  let P := fun n : ℕ => ((D n).rawEdge, (D n).fullMass)
  have hMem (n : ℕ) : P n ∈ rawTrialBox ι := (D n).rawTrial_mem_box hS (fun i => (hq i).le) (hη n)
  obtain ⟨p, _, φ, hφ, hLimit⟩ := (rawTrialBox_isCompact (ι := ι)).tendsto_subseq (x := P) hMem
  rcases p with ⟨x, r⟩
  have hL : Tendsto (fun n => ((D (φ n)).rawEdge, (D (φ n)).fullMass)) atTop (nhds (x, r)) := hLimit
  exact ⟨x, dyson_raw_limit_optimal S q hS hq (fun n => η (φ n)) (fun n => hη (φ n))
    (hZero.comp hφ.tendsto_atTop) (fun n => D (φ n)) x r hL⟩

theorem zeroHeightDysonPotential_isGreatest (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    IsGreatest {v : ℝ | ∃ x : Profile ι, AdmissibleEdgeProfile S x ∧ v = edgeVariationalFunctional S q x}
      (zeroHeightDysonPotential S q hS hq) := by
  obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
  refine ⟨⟨x, hx, he.symm⟩, ?_⟩
  rintro v ⟨y, hy, rfl⟩
  exact zeroHeightDysonPotential_variational_upper hS hq hy

end EllipticLaw.Section4
