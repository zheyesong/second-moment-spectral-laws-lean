module

public import EllipticLaw.Appendix.UniformCubeCentralLimit
public import EllipticLaw.Appendix.LogSobolevConcentration
public import Mathlib.Algebra.Order.Chebyshev

/-! # Dimension independent concentration for normalized cube sums -/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def normalizedCubeBlockSumLinear (d m : ℕ) :
    Coordinates (euclideanBlockDimension d m) →ₗ[ℝ] Coordinates d where
  toFun x := normalizedCubeSum d m (euclideanUnpack d m x)
  map_add' x y := by
    simp only [euclideanUnpack_add, normalizedCubeSum, Pi.add_apply,
      Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    simp only [euclideanUnpack_smul, normalizedCubeSum, Pi.smul_apply,
      ← Finset.smul_sum, smul_smul, mul_comm, RingHom.id_apply]

def normalizedCubeBlockSum (d m : ℕ) :
    Coordinates (euclideanBlockDimension d m) →L[ℝ] Coordinates d :=
  (normalizedCubeBlockSumLinear d m).toContinuousLinearMap

theorem normalizedCubeBlockSum_norm_le (d m : ℕ)
    (x : Coordinates (euclideanBlockDimension d m)) :
    ‖normalizedCubeBlockSum d m x‖ ≤ ‖x‖ := by
  by_cases hm : m=0
  · subst m
    simp [normalizedCubeBlockSum, normalizedCubeBlockSumLinear, normalizedCubeSum]
  have hmpos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsqrt : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmpos
  have hsum := norm_sum_le Finset.univ (fun i => euclideanUnpack d m x i)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : Fin m => ‖euclideanUnpack d m x i‖)
  simp only [Finset.card_univ, Fintype.card_fin, euclideanUnpack_norm_square] at hcs
  have hsq : ‖∑ i : Fin m, euclideanUnpack d m x i‖^2 ≤ (m:ℝ)*‖x‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs
  change ‖(Real.sqrt (m:ℝ))⁻¹ • ∑ i : Fin m, euclideanUnpack d m x i‖ ≤ ‖x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt.le)]
  have hb : ‖∑ i : Fin m, euclideanUnpack d m x i‖ ≤ Real.sqrt (m:ℝ)*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsqrt.le (norm_nonneg x))).mp
    calc
      _ ≤ (m:ℝ)*‖x‖^2 := hsq
      _ = _ := by rw [mul_pow, Real.sq_sqrt hmpos.le]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hsqrt.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hsqrt.ne', one_mul])

theorem normalizedCubeBlockSum_opNorm_le (d m : ℕ) : ‖normalizedCubeBlockSum d m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using normalizedCubeBlockSum_norm_le d m x

theorem normalizedCubeBlockSum_measurePreserving (d m : ℕ) :
    MeasurePreserving (normalizedCubeBlockSum d m)
      (euclideanBlockLaw (standardizedCube d) m) (normalizedCubeSumLaw d m) := by
  have h1 := euclideanUnpack_measurePreserving (standardizedCube d) m
  have h2 : MeasurePreserving (normalizedCubeSum d m)
      (Measure.pi (fun _ : Fin m => standardizedCube d)) (normalizedCubeSumLaw d m) :=
    ⟨(normalizedCubeSum_continuous d m).measurable, rfl⟩
  exact h2.comp h1

theorem standardizedCube_logSobolev (d : ℕ) : HasLogSobolev (standardizedCube d) 48 := by
  have h := uniformCube_logSobolev d sqrt_three_pos
  norm_num only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h
  exact h

theorem normalizedCubeSumLaw_ae_norm_bounded (d m : ℕ) :
    ∃ B : ℝ, ∀ᵐ x ∂normalizedCubeSumLaw d m, ‖x‖ ≤ B := by
  obtain ⟨B,hB⟩ := euclideanBlockLaw_ae_norm_bounded (standardizedCube d)
    (uniformCube_norm_le d sqrt_three_pos.le) m
  refine ⟨B,?_⟩
  rw [← (normalizedCubeBlockSum_measurePreserving d m).map_eq,
    ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  exact hB.mono (fun x hx => (normalizedCubeBlockSum_norm_le d m x).trans hx)

theorem normalizedCubeSumLaw_log_mgf_bound (d m : ℕ)
    {F : Coordinates d → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ x, ‖fderiv ℝ F x‖ ≤ L) (t : ℝ) :
    Real.log (mgf F (normalizedCubeSumLaw d m) t) ≤
      t*(∫ x, F x ∂normalizedCubeSumLaw d m)+12*L^2*t^2 := by
  let T := normalizedCubeBlockSum d m
  let μ := euclideanBlockLaw (standardizedCube d) m
  obtain ⟨B,hB⟩ := euclideanBlockLaw_ae_norm_bounded (standardizedCube d)
    (uniformCube_norm_le d sqrt_three_pos.le) m
  have hLS := (standardizedCube_logSobolev d).independent_blocks (standardizedCube d)
    (uniformCube_norm_le d sqrt_three_pos.le) m
  have hFT : ContDiff ℝ 1 (fun x => F (T x)) := hF.comp T.contDiff
  have hD : ∀ᵐ x ∂μ, ‖fderiv ℝ (fun y => F (T y)) x‖ ≤ L := by
    apply ae_of_all
    intro x
    have hder : HasFDerivAt (fun y => F (T y)) ((fderiv ℝ F (T x)).comp T) x :=
      (hF.differentiable (by norm_num) (T x)).hasFDerivAt.comp x T.hasFDerivAt
    rw [hder.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hgrad _) (normalizedCubeBlockSum_opNorm_le d m) (norm_nonneg _) hL).trans_eq
        (mul_one L))
  have hh := hLS.log_mgf_bound μ hB hFT hD t
  have hMP := normalizedCubeBlockSum_measurePreserving d m
  have hmean := integral_comp_measurePreserving hMP hF.continuous.measurable.aestronglyMeasurable
  have hexp := integral_comp_measurePreserving hMP (g := fun x => Real.exp (t*F x))
    ((continuous_const.mul hF.continuous).rexp.measurable.aestronglyMeasurable)
  change Real.log (∫ x, Real.exp (t*F (T x)) ∂μ) ≤ _ at hh
  rw [hexp,hmean] at hh
  convert! hh using 1 <;> ring

end EllipticLaw
