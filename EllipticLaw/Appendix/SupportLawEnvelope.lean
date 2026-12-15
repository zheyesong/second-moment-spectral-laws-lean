module

public import EllipticLaw.Appendix.AdmissibleStarSupportLaw
public import EllipticLaw.Appendix.UniformProjectedPairBounds
public import EllipticLaw.Appendix.UniformProjectedDiagonalBounds

/-! # Common density and mixed-moment bounds on the fixed supports -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def HasStarLawEnvelope {P : PairLaw} {D : DiagonalLaw} (L : StarSupportLaw P D)
    (B : ℝ≥0) (M : ℝ) : Prop :=
  L.pairMeasure ≤ (B:ℝ≥0∞) • volume ∧
  L.diagonalMeasure ≤ (B:ℝ≥0∞) • volume ∧
  (∫ x, ‖P.U x*P.V x‖^2 ∂L.pairMeasure) ≤ M

theorem StarSupportLaw.pair_norm_square_bound {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) :
    (∫ x : Coordinates P.dim, ‖x‖^2 ∂L.pairMeasure) ≤ 2*P.coordinateControl :=
  P.coordinate_secondMoment_bound L.pairMeasure L.pairCoordinates_memLp L.variance_U L.variance_V

theorem StarSupportLaw.diagonal_norm_square_bound {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) :
    (∫ x : Coordinates D.dim, ‖x‖^2 ∂L.diagonalMeasure) ≤ D.coordinateControl :=
  D.coordinate_secondMoment_bound L.diagonalMeasure L.diagonalCoordinates_memLp L.diagonal_variance

theorem StarSupportLaw.centeredProduct_norm_square_bound {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) {B : ℝ≥0} {M : ℝ} (h : HasStarLawEnvelope L B M) :
    (∫ x, ‖P.U x*P.V x-P.tau‖^2 ∂L.pairMeasure) ≤ 2*M+2*‖P.tau‖^2 := by
  have hi := memLp_norm_square_integrable L.mixed_memLp
  have hc := memLp_norm_square_integrable L.centeredProduct_memLp
  have hp (x : Coordinates P.dim) : ‖P.U x*P.V x-P.tau‖^2 ≤
      2*‖P.U x*P.V x‖^2+2*‖P.tau‖^2 := by
    have hn := norm_sub_le (P.U x*P.V x) P.tau
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖P.U x*P.V x‖-‖P.tau‖)]
  have hh := integral_mono hc ((hi.const_mul 2).add (integrable_const (2*‖P.tau‖^2))) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  linarith [h.2.2]

theorem supportLaw_projectedPair_uniform (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
      (∀ L : StarSupportLaw P D, HasStarLawEnvelope L B M →
        ∀ (l : Fin P.dim → ℝ) (β : ℂ),
        Integrable (fun x => P.projectedLocalPolynomial l β x^2) L.pairMeasure ∧
        (∫ x, P.projectedLocalPolynomial l β x^2 ∂L.pairMeasure) ≤ V*P.projectedLocalEnergy l β) ∧
      (∀ L : StarSupportLaw P D, HasStarLawEnvelope L B M →
        ∀ (l : Fin P.dim → ℝ) (β : ℂ), 0 < P.projectedLocalEnergy l β → ∀ w : ℂ,
        HasPowerSmallBall L.pairMeasure
          (fun x => (P.projectedLocalPolynomial l β x:ℂ)/(Real.sqrt (P.projectedLocalEnergy l β):ℂ)-w)
          C (1/6)) := by
  let Mx := 2*P.coordinateControl
  let My := 2*M+2*‖P.tau‖^2
  have hMx : 0 ≤ Mx := mul_nonneg (by norm_num) P.coordinateControl_nonneg
  have hMy : 0 ≤ My := by dsimp only [My]; positivity
  obtain ⟨V,hV,hVar⟩ := P.projectedLocal_secondMoment_uniform hMx hMy
  let C := (max (256*(B:ℝ)+Mx) 1)*2^(1/6:ℝ)
  refine ⟨C,V,by dsimp only [C]; positivity,hV,?_,?_⟩
  · intro L hL l β
    exact hVar L.pairMeasure L.pairCoordinates_memLp L.centeredProduct_memLp
      L.pair_norm_square_bound (L.centeredProduct_norm_square_bound hL) l β
  · intro L hL l β hE w
    have hh := P.projectedLocal_normalizedSmallBall L.pairMeasure hL.1 L.pairCoordinates_memLp l β w hE
    apply hh.mono_constant
    dsimp only [C]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact max_le_max_right 1 (by linarith [L.pair_norm_square_bound])

theorem supportLaw_projectedDiagonal_uniform (P : PairLaw) (D : DiagonalLaw)
    (B : ℝ≥0) (M : ℝ) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
      (∀ L : StarSupportLaw P D, HasStarLawEnvelope L B M →
        ∀ l : Fin D.dim → ℝ,
        Integrable (fun x => realCoordinateProjection l x^2) L.diagonalMeasure ∧
        (∫ x, realCoordinateProjection l x^2 ∂L.diagonalMeasure) ≤ V*realRowEnergy l) ∧
      (∀ L : StarSupportLaw P D, HasStarLawEnvelope L B M →
        ∀ l : Fin D.dim → ℝ, 0 < realRowEnergy l → ∀ w : ℂ,
        HasPowerSmallBall L.diagonalMeasure
          (fun x => (realCoordinateProjection l x:ℂ)/(Real.sqrt (realRowEnergy l):ℂ)-w) C (1/6)) := by
  let T := D.coordinateControl
  have hT : 0 ≤ T := D.coordinateControl_nonneg
  let C := 32*(B:ℝ)+T+1
  refine ⟨C,T+1,by dsimp only [C]; positivity,by positivity,?_,?_⟩
  · intro L hL l
    have hEl := realRowEnergy_nonneg l
    have hI := memLp_norm_square_integrable L.diagonalCoordinates_memLp
    have hpoint := realCoordinateProjection_square_bound l
    have hq : Measurable (realCoordinateProjection l) := by unfold realCoordinateProjection; fun_prop
    have hi : Integrable (fun x => realCoordinateProjection l x^2) L.diagonalMeasure := by
      apply (hI.const_mul (realRowEnergy l)).mono' (hq.pow_const 2).aestronglyMeasurable
      exact ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hpoint x)
    refine ⟨hi,?_⟩
    have hh := integral_mono hi (hI.const_mul _) hpoint
    rw [integral_const_mul] at hh
    have hb := mul_le_mul_of_nonneg_left L.diagonal_norm_square_bound hEl
    dsimp only [T] at *
    nlinarith
  · intro L hL l hE w
    let a : Fin D.dim → ℂ := fun i => (l i:ℂ)
    have hea : coefficientEnergy a = realRowEnergy l := (realRowEnergy_eq_complex l).symm
    have hn : coefficientEnergy (normalizedLinearCoefficients a)=1 :=
      normalizedLinearCoefficients_energy a (by rw [hea]; exact hE)
    have hh := coordinate_projection_powerSmallBall D.dim_pos
      (D.dim_le_two.trans (by norm_num)) L.diagonalMeasure hL.2.1 L.diagonalCoordinates_memLp
      (normalizedLinearCoefficients a) hn w
    have hf : (fun x : Coordinates D.dim => coordinateLinearForm (normalizedLinearCoefficients a) (fun j => x j)-w) =
        (fun x => (realCoordinateProjection l x:ℂ)/(Real.sqrt (realRowEnergy l):ℂ)-w) := by
      funext x
      rw [normalizedLinearCoefficients_form,hea,← realCoordinateProjection_complex]
    rw [hf] at hh
    exact (hh.mono_constant (by dsimp only [C,T]; linarith [L.diagonal_norm_square_bound])).mono_power
      (by dsimp only [C]; positivity) (by norm_num)

end EllipticLaw
