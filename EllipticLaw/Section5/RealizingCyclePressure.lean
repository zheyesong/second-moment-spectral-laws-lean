module

public import EllipticLaw.Section5.QuantileMidpointPressure

/-! # The actual realizing-cycle pressure approximates the target pressure -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem realizing_cycle_pressure_error {m : ℕ} [NeZero m]
    (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => squaredRadiusDistribution (ν : Measure ℂ) q / q) (Ioi 0))
    {L : ℕ} (hL : 0 < L) (t : ℝ) :
    |scalarPermanentPressure (realizingCycleProfile (m := m) ν L) t - radialLogPressure ν t| ≤
      (1 + 2 * Real.log 2 + |t|) / (L + 1 : ℝ) + (Real.log (m + 1 : ℝ) + |t|) / m := by
  let Q := radialQuantile (squaredRadiusDistribution (ν : Measure ℂ))
  obtain ⟨hQ, hMono, hQRatio⟩ := admissible_radial_quantile_properties ν hBound hRatio
  let a : Fin m → ℝ := fun j => Q (cycleMidpoint j)
  have ha (j : Fin m) : 0 ≤ a j := (hQ _ ⟨(cycleMidpoint_mem j).1, (cycleMidpoint_mem j).2.le⟩).1
  have ha1 (j : Fin m) : a j ≤ 1 :=
    (hQ _ ⟨(cycleMidpoint_mem j).1, (cycleMidpoint_mem j).2.le⟩).2.1.trans (cycleMidpoint_mem j).2.le
  have hAMono : Antitone a := fun i j hij => hMono
    ⟨(cycleMidpoint_mem j).1.le, (cycleMidpoint_mem j).2.le⟩
    ⟨(cycleMidpoint_mem i).1.le, (cycleMidpoint_mem i).2.le⟩ (cycleMidpoint_antitone hij)
  have hARatio : Antitone (fun j => a j / cycleMidpoint j) := fun i j hij => hQRatio
    ⟨(cycleMidpoint_mem j).1, (cycleMidpoint_mem j).2.le⟩
    ⟨(cycleMidpoint_mem i).1, (cycleMidpoint_mem i).2.le⟩ (cycleMidpoint_antitone hij)
  have hPerm := midpoint_cycle_permanent_pressure_error a ha ha1 hAMono hARatio hL (Fin.last L) t
  have hQ1 : ∀ p ∈ Icc (0 : ℝ) 1, Q p ≤ 1 := fun p hp =>
    (radialQuantile_mem (admissible_squared_cdf_continuousOn ν hRatio)
      (squared_cdf_one_of_unit_bound ν hBound) hp.2).1.2
  have hQuad := quantile_midpoint_integral_error (m := m) Q hMono hQ1 t
  rw [clamped_target_quantile_integral ν hBound hRatio t] at hQuad
  have hPerm' : |scalarPermanentPressure (realizingCycleProfile (m := m) ν L) t -
      (∑ j : Fin m, clippedQuantileLog t (a j)) / m| ≤
      (1 + 2 * Real.log 2 + |t|) / (L + 1 : ℝ) + Real.log (m + 1 : ℝ) / m := by
    unfold scalarPermanentPressure activityMatrix realizingCycleProfile
    have hWeights : quantileCycleWeight (radialQuantile
        (squaredRadiusDistribution (ν : Measure ℂ))) L (m := m) =
        fun j : Fin m => (a j / cycleMidpoint j) ^ L := by funext j; rfl
    rw [hWeights]
    simpa only [
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, a, Q] using hPerm
  have hTri := abs_sub_le (scalarPermanentPressure (realizingCycleProfile (m := m) ν L) t)
    ((∑ j : Fin m, clippedQuantileLog t (a j)) / m) (radialLogPressure ν t)
  exact (hTri.trans (add_le_add hPerm' hQuad)).trans_eq (by ring)

end EllipticLaw.Section5
