module

public import EllipticLaw.Appendix.NormalizedCubeSumConcentration
public import Mathlib.Probability.Moments.Variance

/-! # Uniform second moments of the normalized cube sums -/

@[expose] public section
noncomputable section
open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem normalizedCubeSumLaw_memLp (d m : ℕ) :
    MemLp (fun x : Coordinates d => x) 2 (normalizedCubeSumLaw d m) := by
  obtain ⟨B,hB⟩ := normalizedCubeSumLaw_ae_norm_bounded d m
  exact MemLp.of_bound aestronglyMeasurable_id B hB

theorem standardizedCube_coordinate_mean (d : ℕ) (i : Fin d) :
    (∫ x : Coordinates d, x i ∂standardizedCube d) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    ((standardizedCube_memLp d).integrable (by norm_num))
  rw [standardizedCube_centered, map_zero] at h
  exact h

theorem standardizedCube_coordinate_variance (d : ℕ) (i : Fin d) :
    variance (fun x : Coordinates d => x i) (standardizedCube d) = 1 := by
  have hlp : MemLp (fun x : Coordinates d => x i) 2 (standardizedCube d) :=
    (standardizedCube_memLp d).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  rw [variance_eq_sub hlp]
  have hs : (∫ x : Coordinates d, (x i)^2 ∂standardizedCube d) = 1 := by
    change (∫ x : Coordinates d, (x i)^2 ∂uniformCube d (Real.sqrt 3)) = 1
    rw [uniformCube_coordinate_square d sqrt_three_pos i, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [Pi.pow_apply, standardizedCube_coordinate_mean, hs, zero_pow (by decide : 2≠0), sub_zero]

theorem normalizedCubeSumLaw_coordinate_square (d m : ℕ) (hm : 0 < m) (i : Fin d) :
    (∫ x : Coordinates d, (x i)^2 ∂normalizedCubeSumLaw d m) = 1 := by
  let μ := Measure.pi (fun _ : Fin m => standardizedCube d)
  let X : Fin m → (Fin m → Coordinates d) → ℝ := fun k x => x k i
  have hX (k : Fin m) : MemLp (X k) 2 μ :=
    ((standardizedCube_memLp d).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin m => standardizedCube d) k)
  have hsum : MemLp (fun x => ∑ k : Fin m, X k x) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ (fun k _ => hX k)
  have hmean : (∫ x, (∑ k : Fin m, X k x) ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun k _ => (hX k).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro k _
    exact (integral_comp_eval (μ := fun _ : Fin m => standardizedCube d)
      (f := fun x : Coordinates d => x i) (by fun_prop)).trans (standardizedCube_coordinate_mean d i)
  have hvar := variance_sum_pi (μ := fun _ : Fin m => standardizedCube d)
    (X := fun (_ : Fin m) (x : Coordinates d) => x i)
    (fun _ => (standardizedCube_memLp d).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i))
  have hvar' : variance (fun x => ∑ k : Fin m, X k x) μ = (m:ℝ) := by
    have he : (∑ k : Fin m, fun x : Fin m → Coordinates d => x k i) =
        (fun x => ∑ k : Fin m, x k i) := by
      funext x
      rw [Finset.sum_apply]
    rw [he] at hvar
    change variance (fun x : Fin m → Coordinates d => ∑ k : Fin m, x k i) μ = _
    simpa only [Finset.sum_apply,standardizedCube_coordinate_variance,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using! hvar
  rw [variance_eq_sub hsum,hmean,zero_pow (by decide : 2≠0),sub_zero] at hvar'
  unfold normalizedCubeSumLaw
  rw [integral_map (normalizedCubeSum_continuous d m).measurable.aemeasurable (by fun_prop)]
  have he (x : Fin m → Coordinates d) : (normalizedCubeSum d m x i)^2 =
      ((Real.sqrt (m:ℝ))⁻¹)^2*(∑ k : Fin m, X k x)^2 := by
    simp only [normalizedCubeSum,PiLp.smul_apply,smul_eq_mul,mul_pow,X]
    congr 2
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ k : Fin m, x k) = _
    rw [map_sum]
    rfl
  simp_rw [he]
  rw [integral_const_mul]
  change ((Real.sqrt (m:ℝ))⁻¹)^2*(∫ x, (∑ k : Fin m, X k x)^2 ∂μ) = 1
  have hv : (∫ x, (∑ k : Fin m, X k x)^2 ∂μ) = (m:ℝ) := hvar'
  rw [hv,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by exact_mod_cast hm.ne')]

theorem normalizedCubeSumLaw_norm_square_le (d m : ℕ) :
    (∫ x : Coordinates d, ‖x‖^2 ∂normalizedCubeSumLaw d m) ≤ d := by
  by_cases hm : m=0
  · subst m
    rw [normalizedCubeSumLaw,integral_map (normalizedCubeSum_continuous d 0).measurable.aemeasurable (by fun_prop)]
    simp only [normalizedCubeSum,Finset.univ_eq_empty,Finset.sum_empty,smul_zero,norm_zero,zero_pow (by decide : 2≠0),integral_zero]
    positivity
  have hcoord (i : Fin d) : Integrable (fun x : Coordinates d => (x i)^2)
      (normalizedCubeSumLaw d m) :=
    memLp_norm_square_integrable ((normalizedCubeSumLaw_memLp d m).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)) |>.congr (ae_of_all _ (fun _ => sq_abs _))
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => hcoord i)]
  simp only [normalizedCubeSumLaw_coordinate_square d m (Nat.pos_of_ne_zero hm),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]

end EllipticLaw
