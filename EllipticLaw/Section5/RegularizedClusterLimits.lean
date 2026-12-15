module

public import EllipticLaw.Section5.LocalL1LimitBounds
public import EllipticLaw.Section4.PointwisePotentialKernel

/-! # Fixed-height local limits and uniform removal determine a unique weak limit -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem regularized_cluster_local_bound (μ : ℕ → ProbabilityMeasure ℂ)
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (U : ℕ → ℂ → ℝ) (hU : ∀ n, PlanarLocallyIntegrable (U n))
    (g : ℂ → ℝ) (hg : PlanarLocallyIntegrable g) (hFixed : TendstoPlanarLocalL1 U g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ν : ProbabilityMeasure ℂ)
    (hWeak : Tendsto (μ ∘ φ) atTop (nhds ν)) (R B : ℝ)
    (hErr : ∀ n, planarLocalDistance (U n) (measureLogPotential (μ n)) R ≤ B) :
    planarLocalDistance g (measureLogPotential ν) R ≤ B := by
  have hTailφ := hTail.comp_strictMono hφ
  have hLogν := weak_limit_logmoment_integrable (μ ∘ φ) ν hWeak (fun n => hLog (φ n)) hTailφ
  have hPot : TendstoPlanarLocalL1 (fun n => measureLogPotential (μ (φ n))) (measureLogPotential ν) :=
    weak_localPotentialDistance_tendsto_of_log_tails (μ ∘ φ) ν hWeak
      (fun n => hLog (φ n)) hLogν hTailφ
  exact planarLocalDistance_limit_le (U ∘ φ) (fun n => measureLogPotential (μ (φ n)))
    g (measureLogPotential ν) (fun n => hU (φ n))
    (fun n => logmoment_measureLogPotential_local_integrable (μ (φ n) : Measure ℂ) (hLog (φ n)))
    hg (logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν)
    (hFixed.comp_strictMono hφ) hPot R B (fun n => hErr (φ n))

theorem weak_limit_of_regularized_local_limits (μ : ℕ → ProbabilityMeasure ℂ)
    (hLog : ∀ n, Integrable (fun w : ℂ => Real.log (1 + ‖w‖ ^ 2)) (μ n))
    (hTail : UniformLogarithmicTails (fun n => (μ n : Measure ℂ)))
    (U : ℝ → ℕ → ℂ → ℝ) (hU : ∀ η, 0 < η → ∀ n, PlanarLocallyIntegrable (U η n))
    (hFixed : ∀ η, 0 < η → ∃ g : ℂ → ℝ, PlanarLocallyIntegrable g ∧ TendstoPlanarLocalL1 (U η) g)
    (C : ℝ → ℝ) (hErr : ∀ η, 0 < η → ∀ n R,
      planarLocalDistance (U η n) (measureLogPotential (μ n)) R ≤ η * C R) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto μ atTop (nhds ν) := by
  have hCompact := isCompact_closure_range_of_uniform_logarithmic_tails μ hLog hTail
  obtain ⟨ν, _, φ, hφ, hWeakφ⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  have hLogν := weak_limit_logmoment_integrable (μ ∘ φ) ν hWeakφ
    (fun n => hLog (φ n)) (hTail.comp_strictMono hφ)
  refine ⟨ν, ?_⟩
  apply hCompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n)))
  intro κ _ hκ
  obtain ⟨ψ, hψ, hWeakψ⟩ := hκ.tendsto_subseq
  have hLogκ := weak_limit_logmoment_integrable (μ ∘ ψ) κ hWeakψ
    (fun n => hLog (ψ n)) (hTail.comp_strictMono hψ)
  apply ProbabilityMeasure.toMeasure_injective
  apply logmoment_measure_eq_of_ae_potential_eq (κ : Measure ℂ) (ν : Measure ℂ) hLogκ hLogν
  apply ae_eq_of_planarLocalDistance_zero
    (logmoment_measureLogPotential_local_integrable (κ : Measure ℂ) hLogκ)
    (logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν)
  intro k
  let R : ℝ := k + 1
  have hBound (η : ℝ) (hη : 0 < η) :
      planarLocalDistance (measureLogPotential κ) (measureLogPotential ν) R ≤ 2 * η * C R := by
    obtain ⟨g, hg, hFix⟩ := hFixed η hη
    have hκBound := regularized_cluster_local_bound μ hLog hTail (U η) (hU η hη)
      g hg hFix hψ κ hWeakψ R (η * C R) (fun n => hErr η hη n R)
    have hνBound := regularized_cluster_local_bound μ hLog hTail (U η) (hU η hη)
      g hg hFix hφ ν hWeakφ R (η * C R) (fun n => hErr η hη n R)
    have hTri := planarLocalDistance_triangle R
      (logmoment_measureLogPotential_local_integrable (κ : Measure ℂ) hLogκ R) (hg R)
      (logmoment_measureLogPotential_local_integrable (ν : Measure ℂ) hLogν R)
    rw [planarLocalDistance_symm (measureLogPotential κ) g] at hTri
    linarith
  have hZero : planarLocalDistance (measureLogPotential κ) (measureLogPotential ν) R ≤ 0 := by
    have hLim := (potentialRecoveryRadius_tendsto.const_mul 2).mul_const (C R)
    simp only [mul_zero, zero_mul] at hLim
    exact ge_of_tendsto hLim (Eventually.of_forall (fun n =>
      hBound _ (potentialRecoveryRadius_pos n)))
  exact le_antisymm hZero (planarLocalDistance_nonneg _ _ _)

end EllipticLaw.Section5
