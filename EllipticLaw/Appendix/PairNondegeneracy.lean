module

public import EllipticLaw.Appendix.PairMoments
public import EllipticLaw.Appendix.HomogeneousLevelSets

/-!
# Appendix A.1: strict positivity of the centered transposition variance

The pair law has a bounded density in its real support coordinates. Nonzero
product levels are null by homogeneity; the zero product level is contained
in the union of two proper linear kernels.
-/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

theorem PairLaw.product_continuous (P : PairLaw) : Continuous (fun x => P.U x * P.V x) :=
  P.U.continuous_of_finiteDimensional.mul P.V.continuous_of_finiteDimensional

theorem PairLaw.product_levelSet_volume_zero (P : PairLaw) (a : ℂ) :
    volume {x : Coordinates P.dim | P.U x * P.V x = a} = 0 := by
  by_cases ha : a = 0
  · subst a
    have hU : LinearMap.ker P.U ≠ ⊤ := by
      intro h
      have hz := LinearMap.ker_eq_top.mp h
      have hv := P.variance_U
      simp [hz] at hv
    have hV : LinearMap.ker P.V ≠ ⊤ := by
      intro h
      have hz := LinearMap.ker_eq_top.mp h
      have hv := P.variance_V
      simp [hz] at hv
    have hu := addHaar_submodule (volume : Measure (Coordinates P.dim)) (LinearMap.ker P.U) hU
    have hv := addHaar_submodule (volume : Measure (Coordinates P.dim)) (LinearMap.ker P.V) hV
    apply measure_mono_null (t := (LinearMap.ker P.U : Set (Coordinates P.dim)) ∪ LinearMap.ker P.V)
    · intro x hx
      exact mul_eq_zero.mp hx
    · exact measure_union_null hu hv
  · apply homogeneousQuadratic_levelSet_null volume (fun x => P.U x * P.V x)
      P.product_continuous.measurable _ ha
    intro r x
    simp only [map_smul, Complex.real_smul]
    push_cast
    ring

theorem PairLaw.product_levelSet_null (P : PairLaw) (a : ℂ) :
    P.law {x | P.U x * P.V x = a} = 0 := by
  obtain ⟨C, hC⟩ := P.bounded_density
  have hvol := P.product_levelSet_volume_zero a
  have h := hC {x | P.U x * P.V x = a}
  have hz : P.law {x | P.U x * P.V x = a} ≤ 0 := by
    simpa only [Measure.smul_apply, smul_eq_mul, hvol, mul_zero] using h
  exact nonpos_iff_eq_zero.mp hz

theorem PairLaw.gamma_pos (P : PairLaw) : 0 < P.gamma := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
    P.centeredProduct_square_integrable).mpr
  have hs : Function.support (fun x => ‖P.U x * P.V x - P.tau‖ ^ 2) =
      {x | P.U x * P.V x = P.tau}ᶜ := by
    ext x
    simp [Function.support, norm_eq_zero, sub_eq_zero]
  have hm : MeasurableSet {x | P.U x * P.V x = P.tau} :=
    measurableSet_eq_fun P.product_continuous.measurable measurable_const
  rw [hs, measure_compl hm (by rw [P.product_levelSet_null]; exact ENNReal.zero_ne_top),
    P.product_levelSet_null]
  simp

end EllipticLaw
