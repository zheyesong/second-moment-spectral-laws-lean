module

public import EllipticLaw.Appendix.PairCoordinateIndependence

/-! # Appendix A.3: square-integrable bilinear forms on two independent pair blocks -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory MeasureTheory.Measure

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- Multiplication of square-integrable functions on independent spaces needs no fourth moments. -/
theorem memLp_two_independent_mul {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → ℂ} {g : Ξ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    MemLp (fun ω : Ω × Ξ => f ω.1 * g ω.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hf.comp_fst ν).aestronglyMeasurable.mul (hg.comp_snd μ).aestronglyMeasurable)).mpr
  simpa only [Pi.mul_apply, norm_mul, mul_pow] using
    (memLp_norm_square_integrable hf).mul_prod (memLp_norm_square_integrable hg)

def coordinateBilinearForm {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x : Coordinates d) (y : Coordinates e) : ℂ :=
  ∑ i, ∑ k, K i k * (x i : ℂ) * (y k : ℂ)

theorem coordinateBilinearForm_left {d e : ℕ} (K : Fin d → Fin e → ℂ)
    (x : Coordinates d) (y : Coordinates e) :
    coordinateBilinearForm K x y =
      coordinateLinearForm (fun k => ∑ i, K i k * (x i : ℂ)) (fun k => y k) := by
  unfold coordinateBilinearForm coordinateLinearForm
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

theorem coordinateBilinearForm_memLp (P Q : PairLaw) (K : Fin P.dim → Fin Q.dim → ℂ) :
    MemLp (fun ω : Coordinates P.dim × Coordinates Q.dim => coordinateBilinearForm K ω.1 ω.2)
      2 (P.law.prod Q.law) := by
  unfold coordinateBilinearForm
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro k _
  have hi := (P.memLp_realCoordinate i).ofReal (K := ℂ)
  have hk := (Q.memLp_realCoordinate k).ofReal (K := ℂ)
  simpa only [mul_assoc] using! (memLp_two_independent_mul hi hk).const_mul (K i k)

theorem coordinateBilinearForm_eq_zero_of_ae (P Q : PairLaw) (K : Fin P.dim → Fin Q.dim → ℂ)
    (hK : (fun ω : Coordinates P.dim × Coordinates Q.dim => coordinateBilinearForm K ω.1 ω.2)
      =ᵐ[P.law.prod Q.law] 0) : K = 0 := by
  have hxy := ae_ae_of_ae_prod hK
  have hx : ∀ᵐ x ∂P.law, (fun k => ∑ i, K i k * (x i : ℂ)) = (0 : Fin Q.dim → ℂ) := by
    filter_upwards [hxy] with x h
    apply Q.coordinateForm_eq_zero_of_ae
    filter_upwards [h] with y hy
    simpa only [coordinateBilinearForm_left, Pi.zero_apply] using hy
  funext i k
  have hk : (fun x : Coordinates P.dim => coordinateLinearForm (fun j => K j k) (fun j => x j))
      =ᵐ[P.law] 0 := by
    filter_upwards [hx] with x h
    exact congrFun h k
  exact congrFun (P.coordinateForm_eq_zero_of_ae (fun j => K j k) hk) i

end EllipticLaw
