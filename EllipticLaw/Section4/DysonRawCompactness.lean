module

public import EllipticLaw.Section4.DysonEntropyIdentity

/-! # Compact raw trials give a uniform scaled Dyson entropy bound -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rawTrialBox (ι : Type*) : Set ((Profile ι) × (ι → ℝ)) :=
  (Set.Icc (fun _ _ : ι => (0 : ℝ)) (fun _ _ => 1)) ×ˢ
    Set.Icc (fun _ : ι => (0 : ℝ)) (fun _ => 1)

theorem rawTrialBox_isCompact : IsCompact (rawTrialBox ι) := isCompact_Icc.prod isCompact_Icc

theorem rawEdgeFunctional_continuous (S : Profile ι) (q : ι → ℝ) :
    Continuous (fun p : Profile ι × (ι → ℝ) => rawEdgeFunctional S q p.1 p.2) := by
  unfold rawEdgeFunctional
  simp only [mul_sub]
  fun_prop

theorem PositiveDysonSolution.rawTrial_mem_box {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) (hη : 0 < η) :
    (D.rawEdge, D.fullMass) ∈ rawTrialBox ι := by
  exact ⟨⟨fun i j => D.rawEdge_nonneg hS i j, fun i j => D.rawEdge_le_one hS hq hη i j⟩,
    ⟨fun i => (D.fullMass_pos hS hη i).le, fun i => D.fullMass_le_one hS hq hη i⟩⟩

theorem rawEdgeFunctional_dyson_bounded (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) :
    ∃ B : ℝ, ∀ η : ℝ, ∀ hη : 0 < η, ∀ D : PositiveDysonSolution S q η,
      rawEdgeFunctional S q D.rawEdge D.fullMass ≤ B := by
  obtain ⟨B, hB⟩ := ((rawTrialBox_isCompact (ι := ι)).image (rawEdgeFunctional_continuous S q)).bddAbove
  exact ⟨B, fun η hη D => hB ⟨(D.rawEdge, D.fullMass), D.rawTrial_mem_box hS hq hη, rfl⟩⟩

theorem dyson_scaled_entropy_bounded (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    ∃ B : ℝ, ∀ η : ℝ, ∀ hη : 0 < η, ∀ D : PositiveDysonSolution S q η,
      η * (∑ i, D.u i * Real.log (D.u i)) + η * (∑ i, D.v i * Real.log (D.v i)) ≤ B := by
  obtain ⟨B, hB⟩ := rawEdgeFunctional_dyson_bounded S q hS (fun i => (hq i).le)
  refine ⟨B - ∑ i, Real.log (q i), ?_⟩
  intro η hη D
  have hLower := D.variational_upper hS hq hη (AdmissibleEdgeProfile.zero S)
  rw [edgeVariationalFunctional_zero] at hLower
  have hh := hB η hη D
  rw [D.raw_entropy_identity hS hq hη] at hh
  linarith

theorem PositiveDysonSolution.finitePotential_le_raw_entropy {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hη : 0 < η) :
    D.finitePotential ≤ rawEdgeFunctional S q D.rawEdge D.fullMass + η * (2 * (Fintype.card ι : ℝ)) := by
  have hu := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_log_self_add_one_nonneg (D.u_pos i).le)
  have hv := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_log_self_add_one_nonneg (D.v_pos i).le)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hu hv
  rw [D.raw_entropy_identity hS hq hη]
  nlinarith

end EllipticLaw.Section4
