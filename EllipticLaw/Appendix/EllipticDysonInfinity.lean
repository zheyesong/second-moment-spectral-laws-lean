module

public import EllipticLaw.Appendix.EllipticDysonDerivative
public import EllipticLaw.Appendix.EllipticDysonZeroMinimum

/-! # Normalization of the Dyson potential at infinite height

A direct variational estimate bounds the difference from `log η` by a constant
times `η⁻²`. This supplies the additive normalization needed to identify a
potential from its resolvent derivative.
-/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipticDysonObjective_ge_log_height {ρ η r : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (z : ℂ)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Real.log η ≤ ellipticDysonObjective ρ z η r := by
  have hden := dysonRatio_closed_denominators
    (show |ρ| < 1 by simpa [abs_of_nonneg hρ] using hρ1) ⟨hr.1.le,hr.2.le⟩
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (sq_pos_of_pos hη) hr.1)
  rw [Real.log_mul (sq_pos_of_pos hη).ne' hr.1.ne', Real.log_pow] at hlog
  have hcost : η^2*r ≤ η^2*r/(1-r) :=
    (le_div_iff₀ (sub_pos.mpr hr.2)).mpr (by
      have hh := mul_le_mul_of_nonneg_left (show 1-r ≤ 1 by linarith [hr.1])
        (mul_nonneg (sq_nonneg η) hr.1.le)
      simpa using hh)
  have hx : 0 ≤ z.re^2*r/(1+ρ*r) := div_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) hden.1.le
  have hy : 0 ≤ z.im^2*r/(1-ρ*r) := div_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) hden.2.le
  unfold ellipticDysonObjective ellipticDysonZeroObjective
  have he : η^2*r/(2*(1-r)) = (η^2*r/(1-r))/2 := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem ellipticDysonPotential_ge_log_height {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (z : ℂ) :
    Real.log η ≤ ellipticDysonPotential ρ z η :=
  ellipticDysonObjective_ge_log_height hρ hρ1 hη z (ellipticDysonParameter_spec hρ hρ1 hη z).1

def ellipticDysonInfinityConstant (ρ : ℝ) (z : ℂ) : ℝ :=
  (1+z.re^2/(1-ρ)+z.im^2/(1-ρ))/2

theorem ellipticDysonPotential_infinity_error {ρ η : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (z : ℂ) :
    ellipticDysonPotential ρ z η-Real.log η ≤ ellipticDysonInfinityConstant ρ z/η^2 := by
  let r := (1+η^2)⁻¹
  have hηsq : 0 < η^2 := sq_pos_of_pos hη
  have hden : 0 < 1+η^2 := by positivity
  have hr0 : 0 < r := inv_pos.mpr hden
  have hr1 : r < 1 := by dsimp [r]; exact (inv_lt_one₀ hden).mpr (by linarith)
  have htrial := ellipticDysonObjective_minimum hρ hρ1 hη z r ⟨hr0,hr1⟩
  have hc : η^2*r/(2*(1-r)) = 1/2 := by
    dsimp [r]
    field_simp [hη.ne']
    <;> ring
  have hlogr : Real.log r = -Real.log (1+η^2) := Real.log_inv _
  unfold ellipticDysonObjective ellipticDysonZeroObjective at htrial
  rw [hc,hlogr] at htrial
  have hA : 0 < 1-ρ := by linarith
  have hxden : 1-ρ ≤ 1+ρ*r := by nlinarith [mul_nonneg hρ hr0.le]
  have hyden : 1-ρ ≤ 1-ρ*r := by nlinarith [mul_le_mul_of_nonneg_left hr1.le hρ]
  have hx := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg z.re) hr0.le) hA hxden
  have hy := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg z.im) hr0.le) hA hyden
  have hrbound : r ≤ 1/η^2 := by
    dsimp [r]
    rw [one_div]
    exact inv_anti₀ hηsq (by linarith)
  have hx' := mul_le_mul_of_nonneg_left hrbound (div_nonneg (sq_nonneg z.re) hA.le)
  have hy' := mul_le_mul_of_nonneg_left hrbound (div_nonneg (sq_nonneg z.im) hA.le)
  have hlog : Real.log (1+η^2)-2*Real.log η ≤ 1/η^2 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hden hηsq)
    rw [Real.log_div hden.ne' hηsq.ne', Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have he : (1+η^2)/η^2-1 = 1/η^2 := by
      field_simp
      <;> ring
    linarith
  unfold ellipticDysonInfinityConstant
  have heX : z.re^2*r/(1-ρ) = (z.re^2/(1-ρ))*r := by ring
  have heY : z.im^2*r/(1-ρ) = (z.im^2/(1-ρ))*r := by ring
  rw [heX] at hx
  rw [heY] at hy
  have heTarget : (1+z.re^2/(1-ρ)+z.im^2/(1-ρ))/2/η^2 =
      (1/η^2+(z.re^2/(1-ρ))*(1/η^2)+(z.im^2/(1-ρ))*(1/η^2))/2 := by ring
  change ellipticDysonPotential ρ z η-Real.log η ≤ (1+z.re^2/(1-ρ)+z.im^2/(1-ρ))/2/η^2
  rw [heTarget]
  linarith

theorem ellipticDysonPotential_infinity {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) :
    Tendsto (fun η => ellipticDysonPotential ρ z η-Real.log η) atTop (nhds 0) := by
  have hlim : Tendsto (fun η : ℝ => ellipticDysonInfinityConstant ρ z/η^2) atTop (nhds 0) := by
    have hh := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2 |>.const_mul (ellipticDysonInfinityConstant ρ z)
    simpa [div_eq_mul_inv] using hh
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    exact sub_nonneg.mpr (ellipticDysonPotential_ge_log_height hρ hρ1 hη z)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    exact ellipticDysonPotential_infinity_error hρ hρ1 hη z

end EllipticLaw
