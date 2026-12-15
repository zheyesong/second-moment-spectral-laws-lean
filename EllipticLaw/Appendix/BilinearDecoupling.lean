module

public import EllipticLaw.Appendix.FourCornerProbability
public import EllipticLaw.Appendix.StarPointwiseDifferences

/-! # Appendix A.3: decoupling a quadratic sublevel event to a bilinear difference -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem bilinear_four_corner_identity {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (a : Coordinates d → ℂ) (b : Coordinates e → ℂ) (w : ℂ)
    (x x' : Coordinates d) (y y' : Coordinates e) :
    coordinateBilinearForm K (x - x') (y - y') =
      ((a x + b y + coordinateBilinearForm K x y - w) -
        (a x' + b y + coordinateBilinearForm K x' y - w)) -
      ((a x + b y' + coordinateBilinearForm K x y' - w) -
        (a x' + b y' + coordinateBilinearForm K x' y' - w)) := by
  rw [coordinateBilinearForm_sub_left, coordinateBilinearForm_sub_right,
    coordinateBilinearForm_sub_right]
  ring

theorem bilinear_decoupling_probability {d e : ℕ}
    (μ : Measure (Coordinates d)) (ν : Measure (Coordinates e))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : Fin d → Fin e → ℂ) {a : Coordinates d → ℂ} {b : Coordinates e → ℂ}
    (ha : Measurable a) (hb : Measurable b) (w : ℂ) (s : ℝ) :
    ((μ.prod ν).real {p | ‖a p.1 + b p.2 + coordinateBilinearForm K p.1 p.2 - w‖ ≤ s}) ^ 4 ≤
      ((μ.prod μ).prod (ν.prod ν)).real
        {p | ‖coordinateBilinearForm K (p.1.1 - p.1.2) (p.2.1 - p.2.2)‖ ≤ 4 * s} := by
  let S := {p : Coordinates d × Coordinates e |
    ‖a p.1 + b p.2 + coordinateBilinearForm K p.1 p.2 - w‖ ≤ s}
  have hS : MeasurableSet S := by
    apply measurableSet_le _ measurable_const
    unfold coordinateBilinearForm
    fun_prop
  have hh := four_corner_probability_bound μ ν hS
  apply hh.trans
  apply measureReal_mono _ (by finiteness)
  intro p hp
  rcases hp with ⟨h1, h2, h3, h4⟩
  change ‖coordinateBilinearForm K (p.1.1 - p.1.2) (p.2.1 - p.2.2)‖ ≤ 4 * s
  rw [bilinear_four_corner_identity K a b w]
  have htri := norm_sub_le
    ((a p.1.1 + b p.2.1 + coordinateBilinearForm K p.1.1 p.2.1 - w) -
      (a p.1.2 + b p.2.1 + coordinateBilinearForm K p.1.2 p.2.1 - w))
    ((a p.1.1 + b p.2.2 + coordinateBilinearForm K p.1.1 p.2.2 - w) -
      (a p.1.2 + b p.2.2 + coordinateBilinearForm K p.1.2 p.2.2 - w))
  have hl := norm_sub_le (a p.1.1 + b p.2.1 + coordinateBilinearForm K p.1.1 p.2.1 - w)
    (a p.1.2 + b p.2.1 + coordinateBilinearForm K p.1.2 p.2.1 - w)
  have hr := norm_sub_le (a p.1.1 + b p.2.2 + coordinateBilinearForm K p.1.1 p.2.2 - w)
    (a p.1.2 + b p.2.2 + coordinateBilinearForm K p.1.2 p.2.2 - w)
  change ‖a p.1.1 + b p.2.1 + coordinateBilinearForm K p.1.1 p.2.1 - w‖ ≤ s at h1
  change ‖a p.1.2 + b p.2.1 + coordinateBilinearForm K p.1.2 p.2.1 - w‖ ≤ s at h2
  change ‖a p.1.1 + b p.2.2 + coordinateBilinearForm K p.1.1 p.2.2 - w‖ ≤ s at h3
  change ‖a p.1.2 + b p.2.2 + coordinateBilinearForm K p.1.2 p.2.2 - w‖ ≤ s at h4
  linarith

end EllipticLaw
