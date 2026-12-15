module

public import EllipticLaw.Appendix.RealStarLocalConcentration
public import EllipticLaw.Appendix.StarLawFamily
public import Mathlib.Probability.Moments.Variance

/-! # Uniform second moments of the centered independent local part -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {P : PairLaw} {D : DiagonalLaw} {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem RealStarCoefficients.blockFunction_centered (c : RealStarCoefficients P D ι)
    (L : StarSupportLaw P D) (b : Option ι) :
    (∫ x, c.blockFunction b x ∂L.blockMeasure b) = 0 := by
  have hPair (a : Fin P.dim → ℝ) : (∫ x, realCoordinateProjection a x ∂L.pairMeasure) = 0 := by
    unfold realCoordinateProjection
    rw [integral_finsetSum _ (fun i _ => ((L.pairCoordinate_memLp i).integrable (by norm_num)).const_mul (a i))]
    simp only [integral_const_mul,L.pairCoordinate_centered,mul_zero,Finset.sum_const_zero]
  have hDiag (a : Fin D.dim → ℝ) : (∫ x, realCoordinateProjection a x ∂L.diagonalMeasure) = 0 := by
    unfold realCoordinateProjection
    rw [integral_finsetSum _ (fun i _ => ((L.diagonalCoordinate_memLp i).integrable (by norm_num)).const_mul (a i))]
    simp only [integral_const_mul,L.diagonalCoordinate_centered,mul_zero,Finset.sum_const_zero]
  cases b with
  | none => exact hDiag c.diagonal
  | some j =>
    have hLin : Integrable (realCoordinateProjection (c.linear j)) L.pairMeasure :=
      integrable_finsetSum _ (fun i _ => ((L.pairCoordinate_memLp i).integrable (by norm_num)).const_mul _)
    have hProd := L.centeredProduct_memLp.integrable (by norm_num)
    have hRe : Integrable (fun x => (c.quadratic j*(P.U x*P.V x-P.tau)).re) L.pairMeasure :=
      (hProd.const_mul _).re
    have hMean : (∫ x, (c.quadratic j*(P.U x*P.V x-P.tau)).re ∂L.pairMeasure) = 0 := by
      have h := integral_re (hProd.const_mul (c.quadratic j))
      simpa only [RCLike.re_eq_complex_re,integral_const_mul,L.centeredProduct_centered,mul_zero,Complex.zero_re] using! h
    change (∫ x, realCoordinateProjection (c.linear j) x+(c.quadratic j*(P.U x*P.V x-P.tau)).re ∂L.pairMeasure) = 0
    rw [integral_add hLin hRe,hPair,hMean,add_zero]

theorem realStar_local_secondMoment_uniform (P : PairLaw) (D : DiagonalLaw) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} [Fintype ι] [LinearOrder ι]
      (c : RealStarCoefficients P D ι) (m : Option ℕ),
      Integrable (fun x => c.localEval x^2) (Measure.pi (realStarBlockLawFamily P D m)) ∧
      (∫ x, c.localEval x^2 ∂(Measure.pi (realStarBlockLawFamily P D m))) ≤ V*c.localEnergy := by
  obtain ⟨Cp,Vp,hCp,hVp,hPair,hPairSB⟩ := P.coordinateLawFamily_projectedLocal_uniform
  obtain ⟨Cd,Vd,hCd,hVd,hDiag,hDiagSB⟩ := D.coordinateLawFamily_projectedLocal_uniform
  let V := max Vp Vd
  refine ⟨V,hVp.trans_le (le_max_left _ _),?_⟩
  intro ι _ _ c m
  let ν := realStarBlockLawFamily P D m (ι := ι)
  let μ := Measure.pi ν
  let q := c.blockFunction
  have hBi (b : Option ι) : Integrable (fun y => q b y^2) (ν b) := by
    cases b with
    | none => exact (hDiag m c.diagonal).1
    | some j => exact (hPair m (c.linear j) (c.quadratic j)).1
  have hMem (b : Option ι) : MemLp (q b) 2 (ν b) :=
    (memLp_two_iff_integrable_sq (c.blockFunction_measurable b).aestronglyMeasurable).mpr (hBi b)
  have hMean (b : Option ι) : (∫ y, q b y ∂ν b) = 0 := by
    have hh := c.blockFunction_centered (starSupportLawFamily P D m) b
    rw [starSupportLawFamily_blockMeasure] at hh
    exact hh
  have hSumMem : MemLp c.localEval 2 μ := memLp_finsetSum _
    (fun b _ => (hMem b).comp_measurePreserving (measurePreserving_eval ν b))
  have hSumMean : (∫ x, c.localEval x ∂μ) = 0 := by
    change (∫ x, ∑ b, q b (x b) ∂μ) = 0
    have hInt (b : Option ι) : Integrable (fun x : (b : Option ι) → starBlockCoordinates P D b => q b (x b)) μ :=
      ((hMem b).comp_measurePreserving (measurePreserving_eval ν b)).integrable (by norm_num)
    rw [integral_finsetSum _ (fun b _ => hInt b)]
    apply Finset.sum_eq_zero
    intro b _
    rw [integral_comp_measurePreserving (measurePreserving_eval ν b) (hMem b).aestronglyMeasurable,hMean]
  have hEq : (∫ x, c.localEval x^2 ∂μ) = ∑ b, ∫ y, q b y^2 ∂ν b := by
    have heq : (∑ b, fun x : (b : Option ι) → starBlockCoordinates P D b => q b (x b)) = c.localEval := by
      funext x
      simp only [Finset.sum_apply]
      rfl
    have hv : variance c.localEval μ = ∑ b, variance (q b) (ν b) := by
      rw [← heq]
      exact variance_sum_pi hMem
    rw [variance_eq_integral hSumMem.aemeasurable,hSumMean] at hv
    simp only [sub_zero] at hv
    simp_rw [variance_eq_integral (hMem _).aemeasurable,hMean,sub_zero] at hv
    exact hv
  refine ⟨(memLp_two_iff_integrable_sq hSumMem.aestronglyMeasurable).mp hSumMem,?_⟩
  rw [hEq]
  calc
    _ ≤ ∑ b, V*c.blockEnergy b := by
      apply Finset.sum_le_sum
      intro b _
      cases b with
      | none => exact (hDiag m c.diagonal).2.trans (mul_le_mul_of_nonneg_right (le_max_right Vp Vd) (c.blockEnergy_nonneg none))
      | some j =>
          exact (hPair m (c.linear j) (c.quadratic j)).2.trans
            (mul_le_mul_of_nonneg_right (le_max_left Vp Vd) (c.blockEnergy_nonneg (some j)))
    _ = V*c.localEnergy := by rw [← Finset.mul_sum]; rfl

end EllipticLaw
