module

public import EllipticLaw.Appendix.NumericStarPolynomial

/-! # Scalar normalization in the exact real projected coefficient energy -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

def RealStarCoefficients.scale (c : RealStarCoefficients P D ι) (r : ℝ) : RealStarCoefficients P D ι where
  diagonal i := r*c.diagonal i
  linear j i := r*c.linear j i
  quadratic j := (r:ℂ)*c.quadratic j
  cross e i j := r*c.cross e i j

theorem realCoordinateProjection_scale {d : ℕ} (a : Fin d → ℝ) (r : ℝ) (x : Coordinates d) :
    realCoordinateProjection (fun i => r*a i) x = r*realCoordinateProjection a x := by
  simp only [realCoordinateProjection,mul_assoc,Finset.mul_sum]

theorem realRowEnergy_scale {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    realRowEnergy (fun i => r*a i) = r^2*realRowEnergy a := by
  simp only [realRowEnergy,mul_pow,Finset.mul_sum]

theorem PairLaw.projectedProductEnergy_scale (P : PairLaw) (β : ℂ) (r : ℝ) :
    P.projectedProductEnergy ((r:ℂ)*β) = r^2*P.projectedProductEnergy β := by
  simp only [projectedProductEnergy,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_pow,Finset.mul_sum]

theorem RealStarCoefficients.blockEnergy_scale (c : RealStarCoefficients P D ι) (r : ℝ) (b : Option ι) :
    (c.scale r).blockEnergy b = r^2*c.blockEnergy b := by
  cases b with
  | none => exact realRowEnergy_scale _ r
  | some j =>
    change realRowEnergy (fun i => r*c.linear j i)+P.projectedProductEnergy ((r:ℂ)*c.quadratic j) = _
    rw [realRowEnergy_scale,PairLaw.projectedProductEnergy_scale]
    change _ = r^2*(realRowEnergy (c.linear j)+P.projectedProductEnergy (c.quadratic j))
    ring

theorem RealStarCoefficients.energy_scale (c : RealStarCoefficients P D ι) (r : ℝ) :
    (c.scale r).energy = r^2*c.energy := by
  simp only [energy,localEnergy]
  simp_rw [blockEnergy_scale]
  simp only [crossEnergy,scale,mul_pow,mul_add,Finset.mul_sum]

theorem RealStarCoefficients.blockFunction_scale (c : RealStarCoefficients P D ι) (r : ℝ)
    (b : Option ι) (x : starBlockCoordinates P D b) :
    (c.scale r).blockFunction b x = r*c.blockFunction b x := by
  cases b with
  | none => exact realCoordinateProjection_scale _ r x
  | some j =>
    change realCoordinateProjection (fun i => r*c.linear j i) x+
      (((r:ℂ)*c.quadratic j)*(P.U x*P.V x-P.tau)).re = _
    rw [realCoordinateProjection_scale,mul_assoc]
    change r*realCoordinateProjection (c.linear j) x+((r:ℂ)*(c.quadratic j*(P.U x*P.V x-P.tau))).re =
      r*(realCoordinateProjection (c.linear j) x+(c.quadratic j*(P.U x*P.V x-P.tau)).re)
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring

theorem RealStarCoefficients.eval_scale (c : RealStarCoefficients P D ι) (r : ℝ)
    (x : (b : Option ι) → starBlockCoordinates P D b) : (c.scale r).eval x = r*c.eval x := by
  simp only [eval,localEval]
  simp_rw [blockFunction_scale]
  simp only [crossEval,scale,mul_add,mul_assoc,Finset.mul_sum]

theorem RealStarCoefficients.energy_nonneg (c : RealStarCoefficients P D ι) : 0 ≤ c.energy :=
  add_nonneg c.localEnergy_nonneg c.crossEnergy_nonneg

end EllipticLaw
