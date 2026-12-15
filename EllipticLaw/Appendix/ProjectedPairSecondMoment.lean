module

public import EllipticLaw.Appendix.ProjectedPairProduct
public import EllipticLaw.Appendix.RealProjectionNormalization

/-! # Uniform second moments in the real projected polynomial coefficient norm -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem PairLaw.projectedLocal_secondMoment_uniform (P : PairLaw) {Mx My : ℝ}
    (hMx : 0 ≤ Mx) (hMy : 0 ≤ My) :
    ∃ V : ℝ, 0 < V ∧ ∀ (μ : Measure (Coordinates P.dim)),
      MemLp (fun x : Coordinates P.dim => x) 2 μ →
      MemLp (fun x => P.U x*P.V x-P.tau) 2 μ →
      (∫ x : Coordinates P.dim, ‖x‖^2 ∂μ) ≤ Mx →
      (∫ x, ‖P.U x*P.V x-P.tau‖^2 ∂μ) ≤ My →
      ∀ (l : Fin P.dim → ℝ) (β : ℂ),
        Integrable (fun x => (realCoordinateProjection l x+(β*(P.U x*P.V x-P.tau)).re)^2) μ ∧
        (∫ x, (realCoordinateProjection l x+(β*(P.U x*P.V x-P.tau)).re)^2 ∂μ) ≤
          V*(realRowEnergy l+P.projectedProductEnergy β) := by
  obtain ⟨K,hK,hLift⟩ := P.projectedProduct_bounded_lift
  let V := 2*Mx+2*K*My+1
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨V,hV,?_⟩
  intro μ hμ hProd hmX hmY l β
  obtain ⟨γ,hγ,hγnorm⟩ := hLift β
  let El := realRowEnergy l
  let Eq := P.projectedProductEnergy β
  have hEl : 0 ≤ El := realRowEnergy_nonneg l
  have hEq : 0 ≤ Eq := P.projectedProductEnergy_nonneg β
  let q : Coordinates P.dim → ℝ := fun x => realCoordinateProjection l x+(β*(P.U x*P.V x-P.tau)).re
  have hU : Measurable P.U := P.U.continuous_of_finiteDimensional.measurable
  have hVmap : Measurable P.V := P.V.continuous_of_finiteDimensional.measurable
  have hq : Measurable q := by dsimp [q]; unfold realCoordinateProjection; fun_prop
  have hquad : ∀ x, (β*(P.U x*P.V x-P.tau)).re^2 ≤ K*Eq*‖P.U x*P.V x-P.tau‖^2 := by
    intro x
    rw [← P.projectedCenteredProduct_value_eq hγ x]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (γ*(P.U x*P.V x-P.tau))) 2
    simp only [sq_abs,norm_mul,mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hγnorm (sq_nonneg _))
  have hpoint : ∀ x, q x^2 ≤ (2*El)*‖x‖^2+(2*K*Eq)*‖P.U x*P.V x-P.tau‖^2 := by
    intro x
    have hl := realCoordinateProjection_square_bound l x
    have hp := hquad x
    change (realCoordinateProjection l x+(β*(P.U x*P.V x-P.tau)).re)^2 ≤ _
    nlinarith [sq_nonneg (realCoordinateProjection l x-(β*(P.U x*P.V x-P.tau)).re)]
  have hIx := memLp_norm_square_integrable hμ
  have hIy := memLp_norm_square_integrable hProd
  have hI : Integrable (fun x => (2*El)*‖x‖^2+(2*K*Eq)*‖P.U x*P.V x-P.tau‖^2) μ :=
    (hIx.const_mul _).add (hIy.const_mul _)
  have hqi : Integrable (fun x => q x^2) μ := by
    apply hI.mono' (hq.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    change ‖q x^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x
  refine ⟨hqi,?_⟩
  calc
    _ ≤ ∫ x, (2*El)*‖x‖^2+(2*K*Eq)*‖P.U x*P.V x-P.tau‖^2 ∂μ := integral_mono hqi hI hpoint
    _ = (2*El)*(∫ x : Coordinates P.dim, ‖x‖^2 ∂μ)+
        (2*K*Eq)*(∫ x, ‖P.U x*P.V x-P.tau‖^2 ∂μ) := by
      rw [integral_add (hIx.const_mul _) (hIy.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ (2*El)*Mx+(2*K*Eq)*My := add_le_add
      (mul_le_mul_of_nonneg_left hmX (by positivity))
      (mul_le_mul_of_nonneg_left hmY (by positivity))
    _ ≤ V*(El+Eq) := by
      have h1 : 0 ≤ 2*Mx*Eq := by positivity
      have h2 : 0 ≤ 2*K*My*El := by positivity
      dsimp [V]
      nlinarith

end EllipticLaw
