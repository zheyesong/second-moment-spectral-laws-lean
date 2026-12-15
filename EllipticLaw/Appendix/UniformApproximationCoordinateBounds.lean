module

public import EllipticLaw.Appendix.CovarianceTraceMoment
public import EllipticLaw.Appendix.IndependentCoordinateSmallBall
public import EllipticLaw.Appendix.CoordinateDifferenceBounds

/-! # Common coordinate bounds for the original laws and every bounded approximation -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def PairLaw.coordinateLawFamily (P : PairLaw) : Option ℕ → Measure (Coordinates P.dim)
  | none => P.law
  | some n => (P.boundedApproximation n).law

def DiagonalLaw.coordinateLawFamily (D : DiagonalLaw) : Option ℕ → Measure (Coordinates D.dim)
  | none => D.law
  | some n => (D.boundedApproximation n).law

instance PairLaw.coordinateLawFamily_probability (P : PairLaw) (m : Option ℕ) :
    IsProbabilityMeasure (P.coordinateLawFamily m) := by cases m <;> dsimp [PairLaw.coordinateLawFamily] <;> infer_instance

instance DiagonalLaw.coordinateLawFamily_probability (D : DiagonalLaw) (m : Option ℕ) :
    IsProbabilityMeasure (D.coordinateLawFamily m) := by cases m <;> dsimp [DiagonalLaw.coordinateLawFamily] <;> infer_instance

theorem PairLaw.coordinateLawFamily_memLp (P : PairLaw) (m : Option ℕ) :
    MemLp (fun x : Coordinates P.dim => x) 2 (P.coordinateLawFamily m) := by
  cases m with
  | none => exact P.memLp_coordinates
  | some n => exact (P.boundedApproximation n).memLp_coordinates

theorem DiagonalLaw.coordinateLawFamily_memLp (D : DiagonalLaw) (m : Option ℕ) :
    MemLp (fun x : Coordinates D.dim => x) 2 (D.coordinateLawFamily m) := by
  cases m with
  | none => exact D.memLp_coordinates
  | some n => exact (D.boundedApproximation n).memLp_coordinates

theorem PairLaw.coordinateLawFamily_uniform_bounds (P : PairLaw) :
    ∃ (B : ℝ≥0) (M : ℝ), 0 ≤ M ∧
      (∀ m, P.coordinateLawFamily m ≤ (B : ℝ≥0∞) • volume) ∧
      (∀ m, (∫ x : Coordinates P.dim, ‖x‖^2 ∂(P.coordinateLawFamily m)) ≤ M) := by
  obtain ⟨B0,h0⟩ := P.bounded_density
  obtain ⟨B1,h1⟩ := P.boundedApproximation_uniform_density
  refine ⟨max B0 B1,∫ x : Coordinates P.dim, ‖x‖^2 ∂P.law,
    integral_nonneg (fun _ => sq_nonneg _),?_,?_⟩
  · intro m
    cases m with
    | none =>
      apply h0.trans
      intro E
      simpa only [Measure.smul_apply,smul_eq_mul,mul_comm] using!
        mul_le_mul_right (show (B0:ℝ≥0∞) ≤ (max B0 B1:ℝ≥0) by exact_mod_cast le_max_left B0 B1) (volume E)
    | some n =>
      apply (h1 n).trans
      intro E
      simpa only [Measure.smul_apply,smul_eq_mul,mul_comm] using!
        mul_le_mul_right (show (B1:ℝ≥0∞) ≤ (max B0 B1:ℝ≥0) by exact_mod_cast le_max_right B0 B1) (volume E)
  · intro m
    cases m with
    | none => exact le_rfl
    | some n => exact (P.boundedApproximation_coordinate_secondMoment n).le

theorem DiagonalLaw.coordinateLawFamily_uniform_bounds (D : DiagonalLaw) :
    ∃ (B : ℝ≥0) (M : ℝ), 0 ≤ M ∧
      (∀ m, D.coordinateLawFamily m ≤ (B : ℝ≥0∞) • volume) ∧
      (∀ m, (∫ x : Coordinates D.dim, ‖x‖^2 ∂(D.coordinateLawFamily m)) ≤ M) := by
  obtain ⟨B0,h0⟩ := D.bounded_density
  obtain ⟨B1,h1⟩ := D.boundedApproximation_uniform_density
  refine ⟨max B0 B1,∫ x : Coordinates D.dim, ‖x‖^2 ∂D.law,
    integral_nonneg (fun _ => sq_nonneg _),?_,?_⟩
  · intro m
    cases m with
    | none =>
      apply h0.trans
      intro E
      simpa only [Measure.smul_apply,smul_eq_mul,mul_comm] using!
        mul_le_mul_right (show (B0:ℝ≥0∞) ≤ (max B0 B1:ℝ≥0) by exact_mod_cast le_max_left B0 B1) (volume E)
    | some n =>
      apply (h1 n).trans
      intro E
      simpa only [Measure.smul_apply,smul_eq_mul,mul_comm] using!
        mul_le_mul_right (show (B1:ℝ≥0∞) ≤ (max B0 B1:ℝ≥0) by exact_mod_cast le_max_right B0 B1) (volume E)
  · intro m
    cases m with
    | none => exact le_rfl
    | some n => exact (D.boundedApproximation_coordinate_secondMoment n).le

theorem PairLaw.independent_coordinate_family_smallBall (P : PairLaw) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (m : ι → Option ℕ)
      (a : ι → Fin P.dim → ℂ), (∑ i, coefficientEnergy (a i)) = 1 → ∀ z : ℂ,
      HasPowerSmallBall (Measure.pi (fun i => P.coordinateLawFamily (m i)))
        (fun x => (∑ i, coordinateLinearForm (a i) (fun j => x i j))-z) A (2/7) := by
  obtain ⟨B,M,hM,hD,hMom⟩ := P.coordinateLawFamily_uniform_bounds
  obtain ⟨A,hA,hh⟩ := independent_coordinate_powerSmallBall (D := B) hM
  refine ⟨A,hA,?_⟩
  intro ι _ m a ha z
  exact hh (fun _ => P.dim) (fun _ => P.dim_pos) (fun _ => P.dim_le_four)
    (fun i => P.coordinateLawFamily (m i)) (fun i => hD (m i))
    (fun i => P.coordinateLawFamily_memLp (m i)) (fun i => hMom (m i)) a ha z

theorem PairLaw.independent_difference_family_smallBall (P : PairLaw) :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type} [Fintype ι] (m : ι → Option ℕ)
      (a : ι → Fin P.dim → ℂ), (∑ i, coefficientEnergy (a i)) = 1 → ∀ z : ℂ,
      HasPowerSmallBall (Measure.pi (fun i => coordinateDifferenceLaw (P.coordinateLawFamily (m i))))
        (fun x => (∑ i, coordinateLinearForm (a i) (fun j => x i j))-z) A (2/7) := by
  obtain ⟨B,M,hM,hD,hMom⟩ := P.coordinateLawFamily_uniform_bounds
  obtain ⟨A,hA,hh⟩ := independent_coordinate_powerSmallBall (D := B) (M := 4*M) (by positivity)
  refine ⟨A,hA,?_⟩
  intro ι _ m a ha z
  apply hh (fun _ => P.dim) (fun _ => P.dim_pos) (fun _ => P.dim_le_four)
    (fun i => coordinateDifferenceLaw (P.coordinateLawFamily (m i)))
    (fun i => coordinateDifferenceLaw_density _ (hD (m i)))
    (fun i => coordinateDifferenceLaw_memLp _ (P.coordinateLawFamily_memLp (m i))) _ a ha z
  intro i
  exact (coordinateDifferenceLaw_secondMoment_bound _ (P.coordinateLawFamily_memLp (m i))).trans (by linarith [hMom (m i)])

end EllipticLaw
