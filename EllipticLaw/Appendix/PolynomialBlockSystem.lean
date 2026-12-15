module

public import EllipticLaw.Appendix.CoefficientScaleLogIntegrability
public import EllipticLaw.Appendix.PairAffineSmallBall
public import EllipticLaw.Appendix.DiagonalAffineSmallBall

/-! # Local polynomial systems used in the determinant log-integrability induction -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure PolynomialBlockSystem {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (φ : ι → Ω → ℂ) where
  measurable : ∀ i, Measurable (φ i)
  memLp : ∀ i, MemLp (φ i) 2 μ
  weight : ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  constant : ℝ
  constant_pos : 0 < constant
  exponent : ℝ
  exponent_pos : 0 < exponent
  smallBall : ∀ c : ι → ℂ, 0 < weightedCoefficientScale weight c →
    HasPowerSmallBall μ (fun x => (∑ i, c i * φ i x) / (weightedCoefficientScale weight c : ℂ)) constant exponent

abbrev PairAffineIndex (P : PairLaw) := Option (Option (Fin P.dim))

def pairAffineFeature (P : PairLaw) : PairAffineIndex P → Coordinates P.dim → ℂ
  | none => fun _ => 1
  | some none => fun x => P.U x * P.V x - P.tau
  | some (some i) => fun x => (x i : ℂ)

def pairAffineWeight (P : PairLaw) : PairAffineIndex P → ℝ
  | some none => P.productMatrixEnergy
  | _ => 1

theorem pairAffineFeature_sum (P : PairLaw) (c : PairAffineIndex P → ℂ) (x : Coordinates P.dim) :
    (∑ i, c i * pairAffineFeature P i x) = c none +
      pairLocalFunction P ((fun i => c (some (some i))), c (some none)) x := by
  simp only [Fintype.sum_option, pairAffineFeature, mul_one, pairLocalFunction, coordinateLinearForm]
  ring

theorem pairAffineFeature_scale (P : PairLaw) (c : PairAffineIndex P → ℂ) :
    weightedCoefficientScale (pairAffineWeight P) c =
      Real.sqrt (‖c none‖ ^ 2 + P.quadraticBlockEnergy (fun i => c (some (some i))) (c (some none))) := by
  unfold weightedCoefficientScale
  simp only [Fintype.sum_option, pairAffineWeight, one_mul]
  congr 1
  unfold PairLaw.quadraticBlockEnergy coefficientEnergy
  ring

def pairPolynomialBlockSystem (P : PairLaw) : PolynomialBlockSystem P.law (pairAffineFeature P) := by
  apply Classical.choice
  obtain ⟨A, hA, hSB⟩ := P.affineBlock_fullScale_smallBall
  refine ⟨?_⟩
  refine ⟨?_, ?_, pairAffineWeight P, ?_, A, hA, 1 / 12, by norm_num, ?_⟩
  · intro i
    cases i with
    | none => exact measurable_const
    | some i =>
      cases i with
      | none => exact (P.product_continuous.sub continuous_const).measurable
      | some i => unfold pairAffineFeature; fun_prop
  · intro i
    cases i with
    | none => exact memLp_const _
    | some i =>
      cases i with
      | none => exact P.memLp_centeredProduct
      | some i =>
        have hh := pairLocalFunction_memLp P (Pi.single i 1, 0)
        have he : pairLocalFunction P (Pi.single i 1, 0) = (fun x => (x i : ℂ)) := by
          funext x
          simp [pairLocalFunction, coordinateLinearForm, Pi.single_apply]
        rw [he] at hh
        exact hh
  · intro i
    cases i with
    | none => exact zero_lt_one
    | some i => cases i <;> first | exact P.productMatrixEnergy_pos | exact zero_lt_one
  · intro c hc
    have hh := hSB (c none) (fun i => c (some (some i))) (c (some none))
      (by rwa [pairAffineFeature_scale] at hc)
    simpa only [pairAffineFeature_sum, pairAffineFeature_scale] using! hh

def diagonalAffineFeature (D : DiagonalLaw) : Option (Fin D.dim) → Coordinates D.dim → ℂ
  | none => fun _ => 1
  | some i => fun x => (x i : ℂ)

def diagonalPolynomialBlockSystem (D : DiagonalLaw) : PolynomialBlockSystem D.law (diagonalAffineFeature D) := by
  apply Classical.choice
  obtain ⟨A, hA, hSB⟩ := D.affineBlock_fullScale_smallBall
  refine ⟨?_⟩
  refine ⟨?_, ?_, fun _ => 1, fun _ => zero_lt_one, A, hA, 1 / 5, by norm_num, ?_⟩
  · intro i
    cases i with
    | none => exact measurable_const
    | some i => unfold diagonalAffineFeature; fun_prop
  · intro i
    cases i with
    | none => exact memLp_const _
    | some i =>
      have hh := diagonalLocalFunction_memLp D (Pi.single i 1)
      have he : diagonalLocalFunction D (Pi.single i 1) = (fun x => (x i : ℂ)) := by
        funext x
        simp [diagonalLocalFunction, coordinateLinearForm, Pi.single_apply]
      rw [he] at hh
      exact hh
  · intro c hc
    have hscale : weightedCoefficientScale (fun _ : Option (Fin D.dim) => (1 : ℝ)) c =
        Real.sqrt (‖c none‖ ^ 2 + coefficientEnergy (fun i => c (some i))) := by
      simp [weightedCoefficientScale, Fintype.sum_option, coefficientEnergy]
    have hsum (x : Coordinates D.dim) : (∑ i, c i * diagonalAffineFeature D i x) =
        c none + diagonalLocalFunction D (fun i => c (some i)) x := by
      simp [Fintype.sum_option, diagonalAffineFeature, diagonalLocalFunction, coordinateLinearForm]
    have hh := hSB (c none) (fun i => c (some i)) (by rwa [hscale] at hc)
    simpa only [hsum, hscale] using! hh

end EllipticLaw
