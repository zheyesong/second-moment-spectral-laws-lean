module

public import EllipticLaw.Section5.WeightedPeriodicBandProfiles
public import EllipticLaw.Section5.BoundedDiagonalMeanSquare

/-! # Diffuse weighted band sequences satisfy all deterministic entry hypotheses -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def weightedPeriodicBandSequence (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) (W : ℕ → ℕ) :
    GeneralProfileSequence where
  S n := weightedPeriodicBandProfile b n (W n)
  nonneg n := weightedPeriodicBandProfile_nonneg b hb n (W n)

theorem weightedPeriodicBandSequence_vanishing (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (W : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) : VanishingMaxEntry (weightedPeriodicBandSequence b hb W) := by
  let m : ℕ → ℕ := fun n => 2 * W n + 1
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hW.eventually (eventually_ge_atTop k)] with n hn
    dsimp [m]
    omega
  refine ⟨fun n => B ^ 2 * (1 / (2 * W n + 1 : ℝ)),
    fun n => weightedPeriodicBandProfile_entry_cap b hb hB hbB n (W n), ?_⟩
  have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm).const_mul (B ^ 2)
  simpa only [Function.comp_def, m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    mul_zero] using h

theorem weightedPeriodicBandSequence_row_bound (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (W : ℕ → ℕ) :
    ∀ n i, (∑ j, (weightedPeriodicBandSequence b hb W).S n i j) ≤ B ^ 2 :=
  fun n => weightedPeriodicBandProfile_row_bound b hb hB hbB n (W n)

theorem weightedPeriodicBandSequence_column_bound (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (W : ℕ → ℕ) :
    ∀ n j, (∑ i, (weightedPeriodicBandSequence b hb W).S n i j) ≤ B ^ 2 := by
  intro n j
  calc
    _ = ∑ i, weightedPeriodicBandProfile b n (W n) j i := Finset.sum_congr rfl
      (fun i _ => weightedPeriodicBandProfile_symmetric b n (W n) i j)
    _ ≤ B ^ 2 := weightedPeriodicBandProfile_row_bound b hb hB hbB n (W n) j

theorem weightedPeriodicBandSequence_asymptotically_symmetric (b : ℝ → ℝ)
    (hb : ∀ x, 0 ≤ b x) (W : ℕ → ℕ) : AsymptoticallySymmetric (weightedPeriodicBandSequence b hb W) := by
  have hZero (n : ℕ) : normalizedAsymmetry ((weightedPeriodicBandSequence b hb W).S n) = 0 := by
    have hEntry (i j : Fin (n + 1)) : weightedPeriodicBandProfile b n (W n) i j -
        weightedPeriodicBandProfile b n (W n) j i = 0 :=
      sub_eq_zero.mpr (weightedPeriodicBandProfile_symmetric b n (W n) i j)
    simp only [normalizedAsymmetry, weightedPeriodicBandSequence, hEntry, abs_zero,
      Finset.sum_const_zero, zero_div]
  simpa only [AsymptoticallySymmetric, hZero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))

theorem sublinear_bandwidth_eventually_small (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, 2 * W n < n + 1 := by
  filter_upwards [hSub.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  have hp : (0 : ℝ) < n + 1 := by positivity
  have h := (div_lt_iff₀ hp).mp hn
  have hh : 2 * (W n : ℝ) < n + 1 := by linarith
  exact_mod_cast hh

theorem periodicBandKernel_eq_uniformStep (n W : ℕ) (hW : 2 * W < n + 1) :
    periodicBandKernel n W = circulantProfile (uniformStepKernel (periodicBandSupport n (W + 1))) := by
  funext i j
  simp only [periodicBandKernel, circulantProfile, uniformStepKernel,
    periodicBandSupport_card_exact n W hW, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

theorem periodicBandKernel_eventually_stochastic (W : ℕ → ℕ)
    (hSub : Tendsto (fun n => (W n : ℝ) / (n + 1 : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ i, (∑ j, periodicBandKernel n (W n) i j) = 1 := by
  filter_upwards [sublinear_bandwidth_eventually_small W hSub] with n hn
  exact periodicBandKernel_stochastic_rows n (W n) hn

end EllipticLaw.Section5
