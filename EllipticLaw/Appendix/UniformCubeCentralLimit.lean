module

public import EllipticLaw.Appendix.CovarianceCubeLaw
public import EllipticLaw.Appendix.EuclideanBlockSampling
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Normalized cube sums converge to the standard Gaussian

This gives bounded approximating measures with dimension independent
logarithmic Sobolev constants for the Gaussian concentration argument.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def normalizedCubeSum (d m : ℕ) (x : Fin m → Coordinates d) : Coordinates d :=
  (Real.sqrt (m:ℝ))⁻¹ • ∑ i, x i

def normalizedCubeSumLaw (d m : ℕ) : Measure (Coordinates d) :=
  Measure.map (normalizedCubeSum d m) (Measure.pi (fun _ : Fin m => standardizedCube d))

theorem normalizedCubeSum_continuous (d m : ℕ) : Continuous (normalizedCubeSum d m) := by
  unfold normalizedCubeSum
  fun_prop

instance normalizedCubeSumLaw_probability (d m : ℕ) :
    IsProbabilityMeasure (normalizedCubeSumLaw d m) := by
  exact (Measure.isProbabilityMeasure_map_iff
    (normalizedCubeSum_continuous d m).measurable.aemeasurable).mpr inferInstance

theorem standardizedCube_charFun (d : ℕ) (t : Coordinates d) :
    charFun (standardizedCube d) t =
      ∏ i : Fin d, charFun (uniformInterval (Real.sqrt 3)) (t i) := by
  have hmap := uniformCube_ofLp_map d sqrt_three_pos
  haveI := uniformInterval_probability sqrt_three_pos
  have he : standardizedCube d =
      Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : Fin d => uniformInterval (Real.sqrt 3))) := by
    rw [← hmap, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, WithLp.toLp_ofLp]
    rw [show (fun x : Coordinates d => x) = id from rfl, Measure.map_id]
    rfl
  rw [he, charFun_pi]

theorem normalizedCubeSumLaw_charFun (d m : ℕ) (t : Coordinates d) :
    charFun (normalizedCubeSumLaw d m) t =
      (charFun (standardizedCube d) ((Real.sqrt (m:ℝ))⁻¹ • t))^m := by
  unfold normalizedCubeSumLaw
  change charFun (Measure.map (fun x : Fin m → Coordinates d =>
    (Real.sqrt (m:ℝ))⁻¹ • ∑ i, x i) _) t = _
  rw [
    charFun_map_smul_comp (by fun_prop), charFun_map_sum_pi_eq_prod]
  simp

theorem uniformInterval_standardized_clt_charFun (t : ℝ) :
    Tendsto (fun m : ℕ =>
      (charFun (uniformInterval (Real.sqrt 3)) ((Real.sqrt (m:ℝ))⁻¹*t))^m)
      atTop (nhds (Complex.exp (-(t:ℂ)^2/2))) := by
  haveI := uniformInterval_probability sqrt_three_pos
  have hmean := uniformInterval_first_moment sqrt_three_pos
  have hvar : (∫ x : ℝ, x^2 ∂uniformInterval (Real.sqrt 3)) = 1 := by
    rw [uniformInterval_second_moment sqrt_three_pos, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [show (fun x : ℝ => x) = id from rfl, Measure.map_id] using!
    tendsto_charFun_inv_sqrt_mul_pow (X := fun x : ℝ => x)
      measurable_id.aemeasurable hmean hvar t

theorem normalizedCubeSumLaw_tendsto (d : ℕ) :
    Tendsto (fun m => (normalizedCubeSumLaw d m).toProbabilityMeasure)
      atTop (nhds (stdGaussian (Coordinates d)).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  change Tendsto (fun m => charFun (normalizedCubeSumLaw d m) t) atTop
    (nhds (charFun (stdGaussian (Coordinates d)) t))
  simp only [normalizedCubeSumLaw_charFun, standardizedCube_charFun,
    PiLp.smul_apply, smul_eq_mul]
  have h := tendsto_finsetProd Finset.univ (fun i _ => uniformInterval_standardized_clt_charFun (t i))
  have he : charFun (stdGaussian (Coordinates d)) t =
      ∏ i : Fin d, Complex.exp (-(t i:ℂ)^2/2) := by
    rw [charFun_stdGaussian, ← Complex.exp_sum]
    congr 1
    rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
  rw [he]
  simpa only [Finset.prod_pow] using! h

end EllipticLaw
