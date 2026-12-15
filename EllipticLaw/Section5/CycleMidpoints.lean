module

public import EllipticLaw.Section5.RadialQuantile
public import EllipticLaw.Section5.WeightedCycleProfiles

/-! # the midpoint quantile weights of the realizing cycle profiles. -/

@[expose] public section
noncomputable section
open scoped BigOperators
open Set MeasureTheory
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} [NeZero m]

def cycleMidpoint (j : Fin m) : ℝ := 1 - ((j.val : ℝ) + 1 / 2) / m

theorem cycleMidpoint_mem (j : Fin m) : cycleMidpoint j ∈ Ioo (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hlt : ((j.val : ℝ) + 1 / 2) / m < 1 := (div_lt_one hm).mpr (by linarith)
  have hpos : 0 < ((j.val : ℝ) + 1 / 2) / m := div_pos (by linarith) hm
  constructor <;> dsimp [cycleMidpoint] <;> linarith

theorem cycleMidpoint_antitone : Antitone (cycleMidpoint (m := m)) := by
  intro i j hij
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hval : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
  have hh := div_le_div_of_nonneg_right (add_le_add_right hval (1 / 2)) hm.le
  simpa only [cycleMidpoint, add_comm] using sub_le_sub_left hh 1

def quantileCycleWeight (Q : ℝ → ℝ) (L : ℕ) (j : Fin m) : ℝ :=
  (Q (cycleMidpoint j) / cycleMidpoint j) ^ L

theorem quantileCycleWeight_bounds (Q : ℝ → ℝ)
    (hQ : ∀ p ∈ Ioc (0 : ℝ) 1, 0 ≤ Q p ∧ Q p ≤ p) (L : ℕ) (j : Fin m) :
    0 ≤ quantileCycleWeight Q L j ∧ quantileCycleWeight Q L j ≤ 1 := by
  have hp := cycleMidpoint_mem j
  have h := hQ _ ⟨hp.1, hp.2.le⟩
  have h0 : 0 ≤ Q (cycleMidpoint j) / cycleMidpoint j := div_nonneg h.1 hp.1.le
  have h1 : Q (cycleMidpoint j) / cycleMidpoint j ≤ 1 := (div_le_one hp.1).mpr h.2
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

theorem quantileCycleWeight_antitone (Q : ℝ → ℝ)
    (hQ : ∀ p ∈ Ioc (0 : ℝ) 1, 0 ≤ Q p)
    (hRatio : MonotoneOn (fun p => Q p / p) (Ioc (0 : ℝ) 1)) (L : ℕ) :
    Antitone (quantileCycleWeight Q L (m := m)) := by
  intro i j hij
  have hi := cycleMidpoint_mem i
  have hj := cycleMidpoint_mem j
  have hh := hRatio ⟨hj.1, hj.2.le⟩ ⟨hi.1, hi.2.le⟩ (cycleMidpoint_antitone hij)
  exact pow_le_pow_left₀ (div_nonneg (hQ _ ⟨hj.1, hj.2.le⟩) hj.1.le) hh _

theorem admissible_target_cycle_weights (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => EllipticLaw.Section4.squaredRadiusDistribution
      (ν : Measure ℂ) q / q) (Ioi 0)) (L : ℕ) :
    let Q := radialQuantile (EllipticLaw.Section4.squaredRadiusDistribution (ν : Measure ℂ))
    (∀ j : Fin m, 0 ≤ quantileCycleWeight Q L j ∧ quantileCycleWeight Q L j ≤ 1) ∧
      Antitone (quantileCycleWeight Q L (m := m)) := by
  dsimp only
  obtain ⟨hQ, hMono, hMonRatio⟩ := admissible_radial_quantile_properties ν hBound hRatio
  exact ⟨quantileCycleWeight_bounds _ (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) L,
    quantileCycleWeight_antitone _ (fun p hp => (hQ p hp).1) hMonRatio L⟩

def realizingCycleProfile (ν : ProbabilityMeasure ℂ) (L : ℕ) :
    EllipticLaw.Profile (Fin (L + 1) × Fin m) :=
  weightedCycleProfile (finRotate (L + 1)) (Fin.last L)
    (quantileCycleWeight (radialQuantile
      (EllipticLaw.Section4.squaredRadiusDistribution (ν : Measure ℂ))) L)

theorem realizingCycleProfile_bounds (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => EllipticLaw.Section4.squaredRadiusDistribution
      (ν : Measure ℂ) q / q) (Ioi 0)) (L : ℕ) :
    (∀ i j, 0 ≤ realizingCycleProfile (m := m) ν L i j) ∧
    (∀ i j, realizingCycleProfile (m := m) ν L i j ≤ 1 / (m : ℝ)) ∧
    (∀ i, (∑ j, realizingCycleProfile (m := m) ν L i j) ≤ 1) ∧
    (∀ j, (∑ i, realizingCycleProfile (m := m) ν L i j) ≤ 1) := by
  have hw := (admissible_target_cycle_weights (m := m) ν hBound hRatio L).1
  unfold realizingCycleProfile
  refine ⟨weightedCycleProfile_nonneg _ _ hw, ?_, weightedCycleProfile_variance_bounds _ _ hw⟩
  intro i j
  simpa only [Fintype.card_fin] using weightedCycleProfile_entry_cap (finRotate (L + 1)) (Fin.last L) hw i j

end EllipticLaw.Section5
