module

public import EllipticLaw.Appendix.RealDifferenceMoments

/-! # A characteristic-function gap uniform over density-controlled block families -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem scalar_abs_tail_secondMoment_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun x : ℝ => x^2) μ) {R : ℝ} (hR : 0 < R) :
    μ.real {x | R < |x|} ≤ (∫ x : ℝ, x^2 ∂μ) / R^2 := by
  have he : {x : ℝ | R < |x|} = (Set.Icc (-R) R)ᶜ := by
    ext x
    change (R < |x|) ↔ ¬(-R ≤ x ∧ x ≤ R)
    rw [← abs_le,not_le]
  rw [he]
  exact scalar_interval_complement_secondMoment_bound μ hμ hR

theorem uniform_characteristic_gap_of_smallBall_secondMoment {C a M : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        Integrable (fun x : ℝ => x^2) μ → (∫ x : ℝ, x^2 ∂μ) ≤ M →
        (∀ w : ℂ, HasPowerSmallBall μ (fun x => (x : ℂ)-w) C a) →
        ∀ t : ℝ, |t| ≤ T → ‖charFun μ t‖ ≤ Real.exp (-c*t^2) := by
  obtain ⟨δ,hδ,hδ1,hδC⟩ := exists_small_power_radius (C := C) ha
  let R := 4 * Real.sqrt (M+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRsq : R^2 = 16*(M+1) := by
    dsimp [R]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  let c := δ^2/(2*Real.pi^2)
  let T := Real.pi/R
  refine ⟨c,T,by dsimp [c]; positivity,by dsimp [T]; positivity,?_⟩
  intro μ _ hμ hm hSB t ht
  obtain ⟨hdi,hdm⟩ := realDifference_secondMoment_bound μ hμ
  have hs : (realDifferenceLaw μ).real {x | |x| ≤ δ} ≤ 1/4 :=
    (realDifference_smallBall μ hC hSB hδ hδ1).trans hδC.le
  have htail : (realDifferenceLaw μ).real {x | R < |x|} ≤ 1/4 := by
    calc
      _ ≤ (∫ x : ℝ, x^2 ∂(realDifferenceLaw μ))/R^2 :=
        scalar_abs_tail_secondMoment_bound _ hdi hR
      _ ≤ (4*M)/R^2 := div_le_div_of_nonneg_right (hdm.trans (by linarith)) (sq_nonneg R)
      _ ≤ 1/4 := by
        apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
        rw [hRsq]
        linarith
  have hp : (1/2:ℝ) ≤ (realDifferenceLaw μ).real {x | δ ≤ |x| ∧ |x| ≤ R} := by
    have hh := shell_probability_lower (realDifferenceLaw μ) hs htail
    norm_num at hh ⊢
    exact hh
  have htr : |t| * R ≤ Real.pi := (le_div_iff₀ hR).mp ht
  have hh := charFun_gaussian_bound_of_difference_shell μ hδ.le htr hp
  convert hh using 1 <;> congr 1 <;> dsimp only [c] <;> ring

end EllipticLaw
