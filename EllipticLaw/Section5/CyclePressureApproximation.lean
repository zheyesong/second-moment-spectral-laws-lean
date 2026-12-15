module

public import EllipticLaw.Section5.ClippedProductPressure

/-! # Quantitative block-cycle pressure approximation, uniform in both sizes -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem midpoint_cycle_permanent_pressure_error {m : ℕ} [NeZero m]
    (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (hMono : Antitone a)
    (hRatio : Antitone (fun j => a j / cycleMidpoint j))
    {L : ℕ} (hL : 0 < L) (c : Fin (L + 1)) (t : ℝ) :
    |Real.log (Matrix.permanent (weightedCycleProfile (finRotate (L + 1)) c
        (fun j => (a j / cycleMidpoint j) ^ L) + Matrix.diagonal (fun _ => Real.exp t))) /
        ((L + 1 : ℝ) * m) -
      (∑ j : Fin m, clippedQuantileLog t (a j)) / m| ≤
        (1 + 2 * Real.log 2 + |t|) / (L + 1 : ℝ) + Real.log (m + 1 : ℝ) / m := by
  let x := Real.log (Matrix.permanent (weightedCycleProfile (finRotate (L + 1)) c
    (fun j => (a j / cycleMidpoint j) ^ L) + Matrix.diagonal (fun _ => Real.exp t))) /
      ((L + 1 : ℝ) * m)
  let y := Real.log (∏ j : Fin m, (a j ^ L + (Real.exp t) ^ (L + 1))) /
    ((L + 1 : ℝ) * m)
  let z := (∑ j : Fin m, scaledClippedQuantileLog (L / (L + 1 : ℝ)) t (a j)) / m
  let v := (∑ j : Fin m, clippedQuantileLog t (a j)) / m
  have hxy : |x - y| ≤ (1 + Real.log 2) / (L + 1 : ℝ) + Real.log (m + 1 : ℝ) / m :=
    midpoint_cycle_permanent_log_product_error a ha hMono hRatio L c (Real.exp_pos t)
  have hyz : |y - z| ≤ Real.log 2 / (L + 1 : ℝ) :=
    cycle_product_pressure_clipping_error a ha hL t
  have hzv : |z - v| ≤ |t| / (L + 1 : ℝ) := by
    simpa only [Fintype.card_fin] using (cycle_pressure_average_clipping_error L t a ha1)
  calc
    _ = |x - v| := rfl
    _ ≤ |x - y| + |y - z| + |z - v| := by
      linarith [abs_sub_le x z v, abs_sub_le x y z]
    _ ≤ _ := (add_le_add (add_le_add hxy hyz) hzv).trans_eq (by ring)

end EllipticLaw.Section5
