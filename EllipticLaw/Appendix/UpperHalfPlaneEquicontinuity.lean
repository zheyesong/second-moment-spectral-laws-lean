module

public import EllipticLaw.Appendix.UpperHalfPlaneUniqueness
public import EllipticLaw.Appendix.NormalizedResolventBlock

/-! # Uniform equicontinuity of normalized expected resolvent blocks -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem upperHalfPlane_equicontinuous_of_resolvent_bound {E : Type*}
    [NormedAddCommGroup E] (F : ℕ → ℂ → E)
    (hF : ∀ n ξ ζ, 0 < ξ.im → 0 < ζ.im →
      ‖F n ξ-F n ζ‖ ≤ 2*‖ξ-ζ‖/(ξ.im*ζ.im)) :
    EquicontinuousOn F positiveImaginaryDomain := by
  apply (equicontinuous_restrict_iff F).mp
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let δ := min (x.val.im/2) (ε*x.val.im^2/4)
  have hx : 0 < x.val.im := x.property
  have hδ : 0 < δ := lt_min (half_pos hx) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro y hxy n
  have hdist : dist (y:ℂ) (x:ℂ) < δ := hxy
  have hab : |y.val.im-x.val.im| ≤ dist (y:ℂ) (x:ℂ) := by
    simpa only [Complex.sub_im,dist_eq_norm] using! Complex.abs_im_le_norm ((y:ℂ)-(x:ℂ))
  have hyhalf : x.val.im/2 < y.val.im := by
    have hh := hdist.trans_le (min_le_left _ _)
    have ha := (abs_le.mp hab).1
    linarith
  have hsmall : dist (x:ℂ) (y:ℂ) < ε*x.val.im^2/4 := by
    rw [dist_comm]
    exact hdist.trans_le (min_le_right _ _)
  have hb := hF n x y hx y.property
  have hden : x.val.im*(x.val.im/2) ≤ x.val.im*y.val.im :=
    mul_le_mul_of_nonneg_left hyhalf.le hx.le
  have hh := div_le_div_of_nonneg_left (show 0 ≤ 2*‖(x:ℂ)-(y:ℂ)‖ by positivity)
    (mul_pos hx (half_pos hx)) hden
  have he : 2*‖(x:ℂ)-(y:ℂ)‖/(x.val.im*(x.val.im/2)) =
      4*dist (x:ℂ) (y:ℂ)/x.val.im^2 := by rw [dist_eq_norm]; ring
  have hstrict : 4*dist (x:ℂ) (y:ℂ)/x.val.im^2 < ε := by
    apply (div_lt_iff₀ (sq_pos_of_pos hx)).mpr
    nlinarith
  rw [dist_eq_norm]
  exact (hb.trans (hh.trans_eq he)).trans_lt hstrict

theorem normalizedMeanReciprocalBlock_equicontinuous (P : PairLaw) (D : DiagonalLaw)
    (S : ProfileSequence) (z : ℂ) :
    EquicontinuousOn (fun n => normalizedMeanReciprocalBlock P D (S.S n) z) positiveImaginaryDomain := by
  apply upperHalfPlane_equicontinuous_of_resolvent_bound
  intro n ξ ζ hξ hζ
  exact normalizedMeanReciprocalBlock_lipschitz P D (Nat.succ_pos n) (S.S n) z hξ hζ

end EllipticLaw
