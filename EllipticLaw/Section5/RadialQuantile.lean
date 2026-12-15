module

public import EllipticLaw.Section5.RadialAdmissibilityRegularity
public import Mathlib.Topology.Order.Compact

/-! # Quantiles for the admissible radial laws in the constructive direction of Theorem 5.3 -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def radialQuantileSet (F : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {q | q ∈ Icc (0 : ℝ) 1 ∧ p ≤ F q}

def radialQuantile (F : ℝ → ℝ) (p : ℝ) : ℝ := sInf (radialQuantileSet F p)

theorem radialQuantileSet_compact {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1)) (p : ℝ) :
    IsCompact (radialQuantileSet F p) := by
  have hc : Continuous (fun q : Icc (0 : ℝ) 1 => F q) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  have hs : IsCompact {q : Icc (0 : ℝ) 1 | p ≤ F q} :=
    (isClosed_le continuous_const hc).isCompact
  have he : radialQuantileSet F p =
      Subtype.val '' {q : Icc (0 : ℝ) 1 | p ≤ F q} := by
    ext q
    simp only [radialQuantileSet, mem_setOf_eq, mem_image, Subtype.exists]
    constructor
    · intro hq
      exact ⟨q, hq.1, hq.2, rfl⟩
    · rintro ⟨r, hr, hp, he⟩
      subst r
      exact ⟨hr, hp⟩
  rw [he]
  exact hs.image continuous_subtype_val

theorem radialQuantileSet_nonempty {F : ℝ → ℝ} (hF1 : F 1 = 1) {p : ℝ} (hp : p ≤ 1) :
    (radialQuantileSet F p).Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by rwa [hF1]⟩

theorem radialQuantileSet_bddBelow (F : ℝ → ℝ) (p : ℝ) : BddBelow (radialQuantileSet F p) :=
  ⟨0, fun _ hq => hq.1.1⟩

theorem radialQuantile_mem {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hF1 : F 1 = 1) {p : ℝ} (hp : p ≤ 1) :
    radialQuantile F p ∈ Icc (0 : ℝ) 1 ∧ p ≤ F (radialQuantile F p) :=
  (radialQuantileSet_compact hF p).sInf_mem (radialQuantileSet_nonempty hF1 hp)

theorem radialQuantile_le_of_cdf {F : ℝ → ℝ} {p q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ F q) : radialQuantile F p ≤ q :=
  csInf_le (radialQuantileSet_bddBelow F p) ⟨hq, hpq⟩

theorem radial_cdf_ge_radius {F : ℝ → ℝ} (hF0 : 0 ≤ F 0) (hF1 : F 1 = 1)
    (hRatio : AntitoneOn (fun q => F q / q) (Ioi 0)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    q ≤ F q := by
  rcases hq.1.eq_or_lt with he | hq0
  · simpa only [← he] using hF0
  · have hh := hRatio hq0 zero_lt_one hq.2
    change F 1 / 1 ≤ F q / q at hh
    rw [hF1, div_one, le_div_iff₀ hq0] at hh
    simpa only [one_mul] using hh

theorem radialQuantile_le_parameter {F : ℝ → ℝ} (hF0 : 0 ≤ F 0) (hF1 : F 1 = 1)
    (hRatio : AntitoneOn (fun q => F q / q) (Ioi 0)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    radialQuantile F p ≤ p :=
  radialQuantile_le_of_cdf hp (radial_cdf_ge_radius hF0 hF1 hRatio hp)

theorem radialQuantile_monotone {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hF1 : F 1 = 1) : MonotoneOn (radialQuantile F) (Icc (0 : ℝ) 1) := by
  intro p hp q hq hpq
  have hMem := radialQuantile_mem hF hF1 hq.2
  exact radialQuantile_le_of_cdf hMem.1 (hpq.trans hMem.2)

theorem radialQuantile_cdf_eq_parameter_of_positive {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1)) (hF1 : F 1 = 1)
    {p : ℝ} (hp : p ≤ 1) (hQ : 0 < radialQuantile F p) :
    F (radialQuantile F p) = p := by
  let Q := radialQuantile F p
  have hMem := radialQuantile_mem hF hF1 hp
  apply le_antisymm _ hMem.2
  by_contra! hlt
  let x : ℕ → ℝ := fun n => Q - Q / (n + 1 : ℝ)
  have hSmall : Tendsto (fun n : ℕ => Q / (n + 1 : ℝ)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Q
  have hxLimit : Tendsto x atTop (nhds Q) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Q)).sub hSmall
  have hxMem (n : ℕ) : x n ∈ Icc (0 : ℝ) 1 := by
    have hd : (0 : ℝ) < n + 1 := by positivity
    have hdiv : Q / (n + 1 : ℝ) ≤ Q := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonneg hQ.le (Nat.cast_nonneg (α := ℝ) n)]
    exact ⟨sub_nonneg.mpr hdiv, (sub_le_self Q (div_nonneg hQ.le hd.le)).trans hMem.1.2⟩
  have hxWithin : Tendsto x atTop (nhdsWithin Q (Icc (0 : ℝ) 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxLimit, Eventually.of_forall hxMem⟩
  have hFt : Tendsto F (nhdsWithin Q (Icc (0 : ℝ) 1)) (nhds (F Q)) := hF.continuousWithinAt hMem.1
  have hFx := hFt.comp hxWithin
  obtain ⟨n, hn⟩ := (hFx.eventually (lt_mem_nhds hlt)).exists
  have hMin : Q ≤ x n := radialQuantile_le_of_cdf (hxMem n) hn.le
  have hPos : 0 < Q / (n + 1 : ℝ) := div_pos hQ (by positivity)
  dsimp only [x] at hMin
  linarith

theorem radialQuantile_ratio_monotone {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1)) (hF1 : F 1 = 1)
    (hRatio : AntitoneOn (fun q => F q / q) (Ioi 0)) :
    MonotoneOn (fun p => radialQuantile F p / p) (Ioc (0 : ℝ) 1) := by
  intro p hp r hr hpr
  have hMp := radialQuantile_mem hF hF1 hp.2
  have hMr := radialQuantile_mem hF hF1 hr.2
  have hQpr := radialQuantile_monotone hF hF1 ⟨hp.1.le, hp.2⟩ ⟨hr.1.le, hr.2⟩ hpr
  by_cases hQp : radialQuantile F p = 0
  · change radialQuantile F p / p ≤ radialQuantile F r / r
    rw [hQp, zero_div]
    exact div_nonneg hMr.1.1 hr.1.le
  · have hQp0 : 0 < radialQuantile F p := lt_of_le_of_ne hMp.1.1 (Ne.symm hQp)
    have hQr0 : 0 < radialQuantile F r := hQp0.trans_le hQpr
    have h := hRatio hQp0 hQr0 hQpr
    change F (radialQuantile F r) / radialQuantile F r ≤
      F (radialQuantile F p) / radialQuantile F p at h
    rw [radialQuantile_cdf_eq_parameter_of_positive hF hF1 hp.2 hQp0,
      radialQuantile_cdf_eq_parameter_of_positive hF hF1 hr.2 hQr0] at h
    change radialQuantile F p / p ≤ radialQuantile F r / r
    apply (div_le_div_iff₀ hp.1 hr.1).mpr
    have hh := (div_le_div_iff₀ hQr0 hQp0).mp h
    nlinarith

theorem radialQuantile_le_iff {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hF1 : F 1 = 1) (hMono : Monotone F) {p q : ℝ} (hp : p ≤ 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    radialQuantile F p ≤ q ↔ p ≤ F q := by
  constructor
  · intro hh
    exact (radialQuantile_mem hF hF1 hp).2.trans (hMono hh)
  · exact radialQuantile_le_of_cdf hq

theorem admissible_squared_cdf_continuousOn (ν : ProbabilityMeasure ℂ)
    (hRatio : AntitoneOn (fun q => EllipticLaw.Section4.squaredRadiusDistribution
      (ν : Measure ℂ) q / q) (Ioi 0)) :
    ContinuousOn (EllipticLaw.Section4.squaredRadiusDistribution (ν : Measure ℂ)) (Icc (0 : ℝ) 1) := by
  let F := EllipticLaw.Section4.squaredRadiusDistribution (ν : Measure ℂ)
  intro q hq
  by_cases hq0 : q = 0
  · subst q
    have hRight : ContinuousWithinAt F (Ioi 0) 0 := by
      change Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds (F 0))
      dsimp [F]
      rw [EllipticLaw.Section4.squaredRadiusDistribution_zero]
      exact EllipticLaw.Section4.squaredRadiusDistribution_tendsto_zero_right _
    have hu := hRight.union (continuousWithinAt_singleton (f := F) (x := 0))
    apply hu.mono
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · exact Or.inl (lt_of_le_of_ne hx.1 (Ne.symm hx0))
  · exact (radial_admissibility_cdf_continuous ν hRatio
      (lt_of_le_of_ne hq.1 (Ne.symm hq0))).continuousWithinAt

theorem squared_cdf_one_of_unit_bound (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1) :
    EllipticLaw.Section4.squaredRadiusDistribution (ν : Measure ℂ) 1 = 1 := by
  have ha : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ^ 2 ≤ 1 := by
    filter_upwards [hBound] with z hz
    nlinarith [norm_nonneg z]
  unfold EllipticLaw.Section4.squaredRadiusDistribution Measure.real
  rw [(mem_ae_iff_prob_eq_one (measurableSet_le (by fun_prop) measurable_const)).mp ha,
    ENNReal.toReal_one]

theorem admissible_radial_quantile_properties (ν : ProbabilityMeasure ℂ)
    (hBound : ∀ᵐ z ∂(ν : Measure ℂ), ‖z‖ ≤ 1)
    (hRatio : AntitoneOn (fun q => EllipticLaw.Section4.squaredRadiusDistribution
      (ν : Measure ℂ) q / q) (Ioi 0)) :
    let F := EllipticLaw.Section4.squaredRadiusDistribution (ν : Measure ℂ)
    let Q := radialQuantile F
    (∀ p ∈ Ioc (0 : ℝ) 1, 0 ≤ Q p ∧ Q p ≤ p ∧ (0 < Q p → F (Q p) = p)) ∧
      MonotoneOn Q (Icc (0 : ℝ) 1) ∧ MonotoneOn (fun p => Q p / p) (Ioc (0 : ℝ) 1) := by
  dsimp only
  have hF := admissible_squared_cdf_continuousOn ν hRatio
  have hF1 := squared_cdf_one_of_unit_bound ν hBound
  refine ⟨?_, radialQuantile_monotone hF hF1, radialQuantile_ratio_monotone hF hF1 hRatio⟩
  intro p hp
  refine ⟨(radialQuantile_mem hF hF1 hp.2).1.1,
    radialQuantile_le_parameter (by exact measureReal_nonneg) hF1 hRatio ⟨hp.1.le, hp.2⟩, ?_⟩
  exact radialQuantile_cdf_eq_parameter_of_positive hF hF1 hp.2

end EllipticLaw.Section5
