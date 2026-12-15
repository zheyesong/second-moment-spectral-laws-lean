module

public import EllipticLaw.Section4.DysonVanishingHeightMass

/-! # A compact raw Dyson limit is an admissible balanced edge profile -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dyson_raw_limit_admissible (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) (hZero : Tendsto η atTop (nhds 0))
    (D : (n : ℕ) → PositiveDysonSolution S q (η n))
    (x : Profile ι) (r : ι → ℝ)
    (hLimit : Tendsto (fun n => ((D n).rawEdge, (D n).fullMass)) atTop (nhds (x, r))) :
    AdmissibleEdgeProfile S x ∧ r = (fun i => ∑ j, x i j) := by
  have hXP : Tendsto (fun n => (D n).rawEdge) atTop (nhds x) := hLimit.fst_nhds
  have hX (i j : ι) : Tendsto (fun n => (D n).rawEdge i j) atTop (nhds (x i j)) := by
    have hRowVec : Tendsto (fun n => (D n).rawEdge i) atTop (nhds (x i)) := tendsto_pi_nhds.mp hXP i
    exact tendsto_pi_nhds.mp hRowVec j
  have hR (i : ι) : Tendsto (fun n => (D n).fullMass i) atTop (nhds (r i)) := tendsto_pi_nhds.mp hLimit.snd_nhds i
  have hRow (i : ι) : Tendsto (fun n => ∑ j, (D n).rawEdge i j) atTop (nhds (∑ j, x i j)) :=
    tendsto_finset_sum _ (fun j _ => hX i j)
  have hCol (i : ι) : Tendsto (fun n => ∑ j, (D n).rawEdge j i) atTop (nhds (∑ j, x j i)) :=
    tendsto_finset_sum _ (fun j _ => hX j i)
  have hMass := dyson_height_green_mass_tendsto_zero S q hS hq η hη hZero D
  have hRowEq (i : ι) : (∑ j, x i j) = r i := by
    have hh : Tendsto (fun n => (∑ j, (D n).rawEdge i j) + η n * (D n).u i)
        atTop (nhds (∑ j, x i j)) := by simpa only [add_zero] using! (hRow i).add (hMass.1 i)
    exact tendsto_nhds_unique (hh.congr' (Eventually.of_forall (fun n => (D n).rawEdge_row i))) (hR i)
  have hColEq (i : ι) : (∑ j, x j i) = r i := by
    have hh : Tendsto (fun n => (∑ j, (D n).rawEdge j i) + η n * (D n).v i)
        atTop (nhds (∑ j, x j i)) := by simpa only [add_zero] using! (hCol i).add (hMass.2 i)
    exact tendsto_nhds_unique (hh.congr' (Eventually.of_forall (fun n => (D n).rawEdge_column i))) (hR i)
  have hAdmissible : AdmissibleEdgeProfile S x := {
    nonneg := fun i j => ge_of_tendsto (hX i j) (Eventually.of_forall (fun n => (D n).rawEdge_nonneg hS i j))
    supported := fun i j hij => by
      have hh := (hX i j).congr' (Eventually.of_forall (fun n => (D n).rawEdge_supported i j hij))
      exact tendsto_nhds_unique hh tendsto_const_nhds
    balanced := fun i => (hRowEq i).trans (hColEq i).symm
    row_le_one := fun i => le_of_tendsto (hRow i) (Eventually.of_forall (fun n =>
      (D n).edge_row_mass_le_one hS (fun j => (hq j).le) (hη n) i))
  }
  exact ⟨hAdmissible, funext (fun i => (hRowEq i).symm)⟩

end EllipticLaw.Section4
