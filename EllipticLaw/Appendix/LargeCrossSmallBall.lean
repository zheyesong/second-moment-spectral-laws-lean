module

public import EllipticLaw.Appendix.QuadraticCrossConcentration

/-! # The large-cross-coefficient case reaches the paper's exponent 1/24 -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem probability_fourth_root_bound {q A s : ℝ} (hq : 0 ≤ q) (hA : 0 ≤ A) (hs : 0 < s)
    (h : q^4 ≤ A*s^(1/6:ℝ)) : q ≤ A^(1/4:ℝ)*s^(1/24:ℝ) := by
  have hh := Real.rpow_le_rpow (pow_nonneg hq 4) h (by norm_num : (0:ℝ) ≤ 1/4)
  have hl : (q^4)^(1/4:ℝ) = q := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hq]
    norm_num
  have hr : (A*s^(1/6:ℝ))^(1/4:ℝ) = A^(1/4:ℝ)*s^(1/24:ℝ) := by
    rw [Real.mul_rpow hA (Real.rpow_nonneg hs.le _),← Real.rpow_mul hs.le]
    norm_num
  rwa [hl,hr] at hh

theorem quadratic_large_cross_probability {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d e : ℕ}
      (μ : Measure (Coordinates d)) (ν : Measure (Coordinates e))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ l : Fin d → ℂ, coefficientEnergy l = 1 → ∀ w : ℂ,
        HasPowerSmallBall μ (fun x => coordinateLinearForm l (fun j => x j)-w) C (2/7)) →
      (∀ l : Fin e → ℂ, coefficientEnergy l = 1 → ∀ w : ℂ,
        HasPowerSmallBall ν (fun x => coordinateLinearForm l (fun j => x j)-w) C (2/7)) →
      ∀ (K : Fin d → Fin e → ℂ) (a : Coordinates d → ℂ) (b : Coordinates e → ℂ),
      Measurable a → Measurable b → ∀ (w : ℂ) (s : ℝ), 0 < s →
      s^(2/3:ℝ)/2 ≤ matrixRowEnergy K →
        (μ.prod ν).real {p | ‖a p.1+b p.2+coordinateBilinearForm K p.1 p.2-w‖ ≤ s} ≤ B*s^(1/24:ℝ) := by
  obtain ⟨L,hL,hbound⟩ := quadratic_cross_fourth_probability hC
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let A := C*L*4^(1/4:ℝ)/(2^(-(1/8:ℝ)))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A^(1/4:ℝ),Real.rpow_pos_of_pos hA _,?_⟩
  intro d e μ ν _ _ hμ hν K a b ha hb w s hs hE
  have hE0 : 0 < matrixRowEnergy K := (div_pos (Real.rpow_pos_of_pos hs _) (by norm_num)).trans_le hE
  have hh := hbound μ ν hμ hν K hE0 a b ha hb w s hs
  have hpow : matrixRowEnergy K^(-(1/8:ℝ)) ≤ s^(-(1/12:ℝ))/(2^(-(1/8:ℝ))) := by
    have h := Real.rpow_le_rpow_of_nonpos
      (show 0 < s^(2/3:ℝ)/2 by positivity) hE (by norm_num : (-(1/8:ℝ)) ≤ 0)
    have he : (s^(2/3:ℝ)/2)^(-(1/8:ℝ)) = s^(-(1/12:ℝ))/(2^(-(1/8:ℝ))) := by
      rw [Real.div_rpow (Real.rpow_nonneg hs.le _) (by norm_num),← Real.rpow_mul hs.le]
      norm_num
    rwa [he] at h
  have hfour : ((μ.prod ν).real {p | ‖a p.1+b p.2+coordinateBilinearForm K p.1 p.2-w‖ ≤ s})^4 ≤
      A*s^(1/6:ℝ) := by
    calc
      _ ≤ C*L*(4*s)^(1/4:ℝ)*matrixRowEnergy K^(-(1/8:ℝ)) := hh
      _ ≤ C*L*(4*s)^(1/4:ℝ)*(s^(-(1/12:ℝ))/(2^(-(1/8:ℝ)))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = A*(s^(1/4:ℝ)*s^(-(1/12:ℝ))) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hs.le]
        dsimp [A]
        ring
      _ = A*s^(1/6:ℝ) := by rw [← Real.rpow_add hs]; norm_num
  exact probability_fourth_root_bound measureReal_nonneg hA.le hs hfour

end EllipticLaw
