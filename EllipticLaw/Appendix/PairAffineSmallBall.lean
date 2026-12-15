module

public import EllipticLaw.Appendix.PairQuadraticSmallBall
public import EllipticLaw.Appendix.PairCoefficientBounds
public import EllipticLaw.Appendix.SmallBallScaleTransfer

/-! # A full coefficient-scale small-ball estimate for one affine pair block -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.quadraticBlockEnergy_div (P : PairLaw) (l : Fin P.dim → ℂ) (β : ℂ) (B : ℝ) :
    P.quadraticBlockEnergy (fun i => l i / (B : ℂ)) (β / (B : ℂ)) =
      P.quadraticBlockEnergy l β / B ^ 2 := by
  unfold PairLaw.quadraticBlockEnergy coefficientEnergy
  simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_div]
  ring

theorem pairLocalFunction_div (P : PairLaw) (l : Fin P.dim → ℂ) (β : ℂ) (B : ℂ)
    (x : Coordinates P.dim) :
    pairLocalFunction P ((fun i => l i / B), β / B) x = pairLocalFunction P (l, β) x / B := by
  simp only [pairLocalFunction, coordinateLinearForm, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring

theorem PairLaw.quadraticBlock_variance_upper (P : PairLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ (l : Fin P.dim → ℂ) (β : ℂ),
      (∫ x, ‖pairLocalFunction P (l, β) x‖ ^ 2 ∂P.law) ≤ V * P.quadraticBlockEnergy l β := by
  obtain ⟨C, hC, hb⟩ := P.localCoefficient_secondMoment_bounds
  let lo := min 1 P.productMatrixEnergy
  have hlo : 0 < lo := lt_min zero_lt_one P.productMatrixEnergy_pos
  refine ⟨C / lo, div_pos hC hlo, ?_⟩
  intro l β
  have hl : 0 ≤ coefficientEnergy l := coefficientEnergy_nonneg _
  have hβ : 0 ≤ ‖β‖ ^ 2 := sq_nonneg _
  have hlo1 : lo ≤ 1 := min_le_left _ _
  have hloH : lo ≤ P.productMatrixEnergy := min_le_right _ _
  have henergy : lo * localCoefficientEnergy (l, β) ≤ P.quadraticBlockEnergy l β := by
    change lo * (coefficientEnergy l + ‖β‖ ^ 2) ≤ coefficientEnergy l + ‖β‖ ^ 2 * P.productMatrixEnergy
    nlinarith
  have he : localCoefficientEnergy (l, β) ≤ P.quadraticBlockEnergy l β / lo :=
    (le_div_iff₀ hlo).mpr (by simpa only [mul_comm] using henergy)
  calc
    _ ≤ C * localCoefficientEnergy (l, β) := (hb (l, β)).2
    _ ≤ C * (P.quadraticBlockEnergy l β / lo) := mul_le_mul_of_nonneg_left he hC.le
    _ = _ := by ring

theorem PairLaw.affineBlock_fullScale_smallBall (P : PairLaw) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : ℂ) (l : Fin P.dim → ℂ) (β : ℂ),
      let M := Real.sqrt (‖c‖ ^ 2 + P.quadraticBlockEnergy l β)
      0 < M → HasPowerSmallBall P.law
        (fun x => (c + pairLocalFunction P (l, β) x) / (M : ℂ)) A (1 / 12) := by
  obtain ⟨C, hC, hsmall⟩ := P.quadraticBlock_smallBall
  obtain ⟨V, hV, hvar⟩ := P.quadraticBlock_variance_upper
  refine ⟨C + 4 * V + 4, by positivity, ?_⟩
  intro c l β M hM
  let B := Real.sqrt (P.quadraticBlockEnergy l β)
  have hE : 0 ≤ P.quadraticBlockEnergy l β :=
    add_nonneg (coefficientEnergy_nonneg l) (mul_nonneg (sq_nonneg _) P.productMatrixEnergy_pos.le)
  have hBsq : B ^ 2 = P.quadraticBlockEnergy l β := Real.sq_sqrt hE
  have hMscale : M ^ 2 = ‖c‖ ^ 2 + B ^ 2 := by
    dsimp only [M]
    rw [Real.sq_sqrt (by rw [← hBsq]; positivity), hBsq]
  have hSB : 0 < B → ∀ w : ℂ, HasPowerSmallBall P.law
      (fun x => ((c + pairLocalFunction P (l, β) x) - w) / (B : ℂ)) C (1 / 6) := by
    intro hBp w
    have he : P.quadraticBlockEnergy (fun i => l i / (B : ℂ)) (β / (B : ℂ)) = 1 := by
      rw [P.quadraticBlockEnergy_div, ← hBsq, div_self (sq_pos_of_pos hBp).ne']
    have hh := hsmall (fun i => l i / (B : ℂ)) (β / (B : ℂ)) ((w - c) / (B : ℂ)) he
    have hfun : (fun x => pairLocalFunction P ((fun i => l i / (B : ℂ)), β / (B : ℂ)) x -
        (w - c) / (B : ℂ)) = (fun x => (c + pairLocalFunction P (l, β) x - w) / (B : ℂ)) := by
      funext x
      rw [pairLocalFunction_div]
      ring
    rwa [hfun] at hh
  have hi : Integrable (fun x => ‖(c + pairLocalFunction P (l, β) x) - c‖ ^ 2) P.law := by
    simpa only [add_sub_cancel_left] using!
      memLp_norm_square_integrable (pairLocalFunction_memLp P (l, β))
  have hv : (∫ x, ‖(c + pairLocalFunction P (l, β) x) - c‖ ^ 2 ∂P.law) ≤ V * B ^ 2 := by
    simpa only [add_sub_cancel_left, hBsq] using! hvar l β
  have hh := smallBall_nonconstant_to_full_scale P.law (fun x => c + pairLocalFunction P (l, β) x) c
    (Real.sqrt_nonneg _) hM hC.le hV.le (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (1 / 6 : ℝ) ≤ 2) hMscale hi hv hSB
  simpa only [show (1 / 6 : ℝ) / 2 = 1 / 12 by norm_num] using hh

end EllipticLaw
