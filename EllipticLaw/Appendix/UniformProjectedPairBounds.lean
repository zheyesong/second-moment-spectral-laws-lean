module

public import EllipticLaw.Appendix.ProjectedPairSmallBall
public import EllipticLaw.Appendix.UniformCenteredProductMoment

/-! # Uniform real projected one-pair estimates for all bounded approximation stages -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.projectedLocal_zero_of_energy_zero (P : PairLaw) (l : Fin P.dim → ℝ) (β : ℂ)
    (hE : P.projectedLocalEnergy l β = 0) (x : Coordinates P.dim) :
    P.projectedLocalPolynomial l β x = 0 := by
  have hl := realRowEnergy_nonneg l
  have hβ := P.projectedProductEnergy_nonneg β
  have hsum : realRowEnergy l+P.projectedProductEnergy β = 0 := hE
  have hel : realRowEnergy l = 0 := by linarith
  have heβ : P.projectedProductEnergy β = 0 := by linarith
  have hlin : realCoordinateProjection l x = 0 := by
    have hh := realCoordinateProjection_square_bound l x
    rw [hel,zero_mul] at hh
    nlinarith
  obtain ⟨K,hK,hLift⟩ := P.projectedProduct_bounded_lift
  obtain ⟨γ,hγ,hγnorm⟩ := hLift β
  have hγ0 : γ = 0 := by
    rw [heβ,mul_zero] at hγnorm
    have hn : ‖γ‖ = 0 := by nlinarith [norm_nonneg γ]
    exact norm_eq_zero.mp hn
  have hquad : (β*(P.U x*P.V x-P.tau)).re = 0 := by
    rw [← P.projectedCenteredProduct_value_eq hγ x,hγ0,zero_mul,Complex.zero_re]
  simp only [projectedLocalPolynomial,hlin,hquad,add_zero]

theorem PairLaw.coordinateLawFamily_projectedLocal_uniform (P : PairLaw) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
      (∀ (m : Option ℕ) (l : Fin P.dim → ℝ) (β : ℂ),
        Integrable (fun x => P.projectedLocalPolynomial l β x^2) (P.coordinateLawFamily m) ∧
        (∫ x, P.projectedLocalPolynomial l β x^2 ∂(P.coordinateLawFamily m)) ≤ V*P.projectedLocalEnergy l β) ∧
      (∀ (m : Option ℕ) (l : Fin P.dim → ℝ) (β : ℂ), 0 < P.projectedLocalEnergy l β →
        ∀ w : ℂ, HasPowerSmallBall (P.coordinateLawFamily m)
          (fun x => (P.projectedLocalPolynomial l β x:ℂ)/(Real.sqrt (P.projectedLocalEnergy l β):ℂ)-w)
          C (1/6)) := by
  obtain ⟨D0,Mx,hMx,hDensity,hMoment⟩ := P.coordinateLawFamily_uniform_bounds
  obtain ⟨My,hMy,hProduct⟩ := P.coordinateLawFamily_centeredProduct_uniform
  obtain ⟨V,hV,hVar⟩ := P.projectedLocal_secondMoment_uniform hMx hMy
  let C := (max (256*(D0:ℝ)+Mx) 1)*2^(1/6:ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,V,hC,hV,?_,?_⟩
  · intro m l β
    exact hVar (P.coordinateLawFamily m) (P.coordinateLawFamily_memLp m)
      (P.coordinateLawFamily_centeredProduct_memLp m) (hMoment m) (hProduct m) l β
  · intro m l β hE w
    have hh := P.projectedLocal_normalizedSmallBall (P.coordinateLawFamily m)
      (hDensity m) (P.coordinateLawFamily_memLp m) l β w hE
    apply hh.mono_constant
    dsimp only [C]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact max_le_max_right 1 (by linarith [hMoment m])

end EllipticLaw
