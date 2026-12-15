module

public import EllipticLaw.Appendix.StarSmallBallTheorem
public import EllipticLaw.Appendix.PairLawReplacement
public import EllipticLaw.Appendix.DiagonalLawReplacement

/-! # Admissible laws on fixed supports

A second law on the same real supports need not preserve the entire real
covariance matrix. The common mixed moment and the prescribed variances suffice
to apply the full star small-ball theorem to each law separately.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem StarSupportLaw.mixed_memLp {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) :
    MemLp (fun x => P.U x * P.V x) 2 L.pairMeasure := by
  convert L.centeredProduct_memLp.add (memLp_const P.tau) using 1
  funext x
  simp only [Pi.add_apply]
  ring

theorem StarSupportLaw.mixed_mean {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) : (∫ x, P.U x * P.V x ∂L.pairMeasure) = P.tau := by
  have h := L.centeredProduct_centered
  rw [integral_sub (L.mixed_memLp.integrable (by norm_num)) (integrable_const _),
    integral_const, probReal_univ, one_smul] at h
  exact sub_eq_zero.mp h

def StarSupportLaw.toPairLaw {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hDensity : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hKappa : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1) : PairLaw := by
  have hU := L.pairCoordinates_memLp.continuousLinearMap_comp P.U.toContinuousLinearMap
  have hV := L.pairCoordinates_memLp.continuousLinearMap_comp P.V.toContinuousLinearMap
  refine {
    dim := P.dim
    dim_pos := P.dim_pos
    dim_le_four := P.dim_le_four
    law := L.pairMeasure
    probability := L.pairProbability
    U := P.U
    V := P.V
    faithful := P.faithful
    bounded_density := hDensity
    integrable_U := hU.integrable (by norm_num)
    integrable_V := hV.integrable (by norm_num)
    centered_U := ?_
    centered_V := ?_
    square_integrable_U := memLp_norm_square_integrable hU
    square_integrable_V := memLp_norm_square_integrable hV
    variance_U := L.variance_U
    variance_V := L.variance_V
    mixed_integrable := memLp_norm_square_integrable L.mixed_memLp
    tau_lt_one := ?_
    kappa_lt_one := hKappa
  }
  · have h := P.U.toContinuousLinearMap.integral_comp_comm
      (L.pairCoordinates_memLp.integrable (by norm_num))
    rw [L.pairCoordinates_centered, map_zero] at h
    exact h
  · have h := P.V.toContinuousLinearMap.integral_comp_comm
      (L.pairCoordinates_memLp.integrable (by norm_num))
    rw [L.pairCoordinates_centered, map_zero] at h
    exact h
  · rw [L.mixed_mean]
    exact P.tau_lt_one

def StarSupportLaw.toDiagonalLaw {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hDensity : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C : ℝ≥0∞) • volume) : DiagonalLaw := by
  have hL := L.diagonalCoordinates_memLp.continuousLinearMap_comp D.label.toContinuousLinearMap
  refine {
    dim := D.dim
    dim_pos := D.dim_pos
    dim_le_two := D.dim_le_two
    law := L.diagonalMeasure
    probability := L.diagonalProbability
    label := D.label
    faithful := D.faithful
    bounded_density := hDensity
    integrable_label := hL.integrable (by norm_num)
    centered := ?_
    square_integrable := memLp_norm_square_integrable hL
    variance := L.diagonal_variance
  }
  have h := D.label.toContinuousLinearMap.integral_comp_comm
    (L.diagonalCoordinates_memLp.integrable (by norm_num))
  rw [L.diagonalCoordinates_centered, map_zero] at h
  exact h

theorem StarSupportLaw.toPairLaw_tau {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) (hDensity : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hKappa : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1) :
    (L.toPairLaw hDensity hKappa).tau = P.tau := L.mixed_mean

theorem starPolynomialEval_toSupportLaws {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C : ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (c : StarFeatureIndex ι P.dim D.dim → ℂ) (x : StarCoordinates P D ι) :
    starPolynomialEval (L.toPairLaw hP hK) (L.toDiagonalLaw hD) c x =
      starPolynomialEval P D c x := by
  unfold starPolynomialEval
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  cases f <;> simp only [starFeatureValue, StarSupportLaw.toPairLaw_tau]
  rfl

theorem starPaperM_toSupportLaws {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C : ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (c : StarFeatureIndex ι P.dim D.dim → ℂ) :
    starPaperM (L.toPairLaw hP hK) (L.toDiagonalLaw hD) c = starPaperM P D c := by
  unfold starPaperM starPaperMSq
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  cases f <;> rfl

theorem starMeasure_toSupportLaws {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C : ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1)
    (ι : Type*) [Fintype ι] :
    starMeasure (L.toPairLaw hP hK) (L.toDiagonalLaw hD) ι = L.starMeasure ι := rfl

theorem original_and_admissible_star_smallBall {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D)
    (hP : ∃ C : ℝ≥0, L.pairMeasure ≤ (C : ℝ≥0∞) • volume)
    (hD : ∃ C : ℝ≥0, L.diagonalMeasure ≤ (C : ℝ≥0∞) • volume)
    (hK : ‖∫ x, P.U x * conj (P.V x) ∂L.pairMeasure‖ < 1) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
        HasPowerSmallBall (starMeasure P D (Fin n))
          (fun x => starPolynomialEval P D c x / (starPaperM P D c : ℂ)) A (1 / 48)) ∧
      (∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
        HasPowerSmallBall (L.starMeasure (Fin n))
          (fun x => starPolynomialEval P D c x / (starPaperM P D c : ℂ)) A (1 / 48)) := by
  obtain ⟨A, hA, hSA⟩ := star_full_smallBall_uniform P D
  obtain ⟨B, hB, hSB⟩ := star_full_smallBall_uniform (L.toPairLaw hP hK) (L.toDiagonalLaw hD)
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_, ?_⟩
  · intro n c hc
    exact (hSA c hc none).mono_constant (le_max_left _ _)
  · intro n c hc
    have h := (hSB c hc none).mono_constant (le_max_right A B)
    simp only [starLawFamily, starMeasure_toSupportLaws, starPolynomialEval_toSupportLaws,
      starPaperM_toSupportLaws] at h
    exact h

end EllipticLaw
