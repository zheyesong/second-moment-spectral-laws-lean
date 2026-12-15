module

public import EllipticLaw.Appendix.FiniteBlockPolynomial
public import EllipticLaw.Appendix.MatrixSupportDecomposition

/-! # The actual determinant uses the proved local polynomial block systems -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def pairAffineCoefficients (P : PairLaw) (c : ℂ) (l : Fin P.dim → ℂ) (β : ℂ) : PairAffineIndex P → ℂ
  | none => c
  | some none => β
  | some (some i) => l i

theorem pairAffineCoefficients_eval (P : PairLaw) (c : ℂ) (l : Fin P.dim → ℂ) (β : ℂ)
    (x : Coordinates P.dim) :
    (∑ i, pairAffineCoefficients P c l β i * pairAffineFeature P i x) =
      c + coordinateLinearForm l (fun i => x i) + β * (P.U x * P.V x - P.tau) := by
  rw [pairAffineFeature_sum]
  simp only [pairAffineCoefficients, pairLocalFunction]
  ring

theorem coordinateLinearForm_const_mul {d : ℕ} (l : Fin d → ℂ) (a : ℂ) (x : Fin d → ℝ) :
    coordinateLinearForm (fun i => a * l i) x = a * coordinateLinearForm l x := by
  simp only [coordinateLinearForm, Finset.mul_sum, mul_assoc]

theorem pairFactor_exists_affine_coefficients (P : PairLaw) (s : ℝ) (upper lower : Bool) :
    ∃ c : PairAffineIndex P → ℂ, ∀ x : Coordinates P.dim,
      pairFactor P s upper lower x = ∑ i, c i * pairAffineFeature P i x := by
  cases upper <;> cases lower
  · refine ⟨pairAffineCoefficients P 1 0 0, fun x => ?_⟩
    rw [pairAffineCoefficients_eval]
    simp [pairFactor, coordinateLinearForm]
  · refine ⟨pairAffineCoefficients P 0
      (fun i => -(Real.sqrt s : ℂ) * linearCoordinateCoefficients P.V i) 0, fun x => ?_⟩
    rw [pairAffineCoefficients_eval, coordinateLinearForm_const_mul]
    rw [← linear_eq_coordinateLinearForm P.V x]
    simp [pairFactor]
  · refine ⟨pairAffineCoefficients P 0
      (fun i => -(Real.sqrt s : ℂ) * linearCoordinateCoefficients P.U i) 0, fun x => ?_⟩
    rw [pairAffineCoefficients_eval, coordinateLinearForm_const_mul]
    rw [← linear_eq_coordinateLinearForm P.U x]
    simp [pairFactor]
  · refine ⟨pairAffineCoefficients P ((Real.sqrt s : ℂ) ^ 2 * P.tau) 0
      ((Real.sqrt s : ℂ) ^ 2), fun x => ?_⟩
    rw [pairAffineCoefficients_eval]
    simp only [pairFactor, ite_true, coordinateLinearForm, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    ring

def diagonalAffineCoefficients (D : DiagonalLaw) (c : ℂ) (l : Fin D.dim → ℂ) : Option (Fin D.dim) → ℂ
  | none => c
  | some i => l i

theorem diagonalAffineCoefficients_eval (D : DiagonalLaw) (c : ℂ) (l : Fin D.dim → ℂ)
    (x : Coordinates D.dim) :
    (∑ i, diagonalAffineCoefficients D c l i * diagonalAffineFeature D i x) =
      c + coordinateLinearForm l (fun i => x i) := by
  simp [Fintype.sum_option, diagonalAffineFeature, diagonalAffineCoefficients, coordinateLinearForm]

theorem diagonalFactor_exists_affine_coefficients (D : DiagonalLaw) (s : ℝ) (z : ℂ) (active : Bool) :
    ∃ c : Option (Fin D.dim) → ℂ, ∀ x : Coordinates D.dim,
      diagonalFactor D s z active x = ∑ i, c i * diagonalAffineFeature D i x := by
  cases active
  · refine ⟨diagonalAffineCoefficients D 1 0, fun x => ?_⟩
    rw [diagonalAffineCoefficients_eval]
    simp [diagonalFactor, coordinateLinearForm]
  · refine ⟨diagonalAffineCoefficients D z
      (fun i => -(Real.sqrt s : ℂ) * linearCoordinateCoefficients D.label i), fun x => ?_⟩
    rw [diagonalAffineCoefficients_eval, coordinateLinearForm_const_mul]
    rw [← linear_eq_coordinateLinearForm D.label x]
    simp [diagonalFactor]
    ring

abbrev matrixBlockAffineIndex (P : PairLaw) (D : DiagonalLaw) {n : ℕ} : MatrixBlockIndex n → Type
  | .inl _ => Option (Fin D.dim)
  | .inr _ => PairAffineIndex P

instance matrixBlockAffineIndex_fintype (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (b : MatrixBlockIndex n) : Fintype (matrixBlockAffineIndex P D b) := by
  cases b <;> infer_instance

def matrixBlockAffineFeature (P : PairLaw) (D : DiagonalLaw) {n : ℕ} :
    (b : MatrixBlockIndex n) → matrixBlockAffineIndex P D b → matrixBlockCoordinates P D n b → ℂ
  | .inl _ => diagonalAffineFeature D
  | .inr _ => pairAffineFeature P

def matrixPolynomialBlockSystem (P : PairLaw) (D : DiagonalLaw) {n : ℕ} :
    (b : MatrixBlockIndex n) → PolynomialBlockSystem (matrixBlockMeasure P D n b) (matrixBlockAffineFeature P D b)
  | .inl _ => diagonalPolynomialBlockSystem D
  | .inr _ => pairPolynomialBlockSystem P

theorem matrixBlockFactor_exists_affine_coefficients (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) (σ : Equiv.Perm (Fin n)) (b : MatrixBlockIndex n) :
    ∃ c : matrixBlockAffineIndex P D b → ℂ, ∀ x : matrixBlockCoordinates P D n b,
      matrixBlockFactor P D S z σ b x = ∑ i, c i * matrixBlockAffineFeature P D b i x := by
  cases b with
  | inl i => exact diagonalFactor_exists_affine_coefficients D (S i i) z _
  | inr e => exact pairFactor_exists_affine_coefficients P (S e.1.1 e.1.2) _ _

end EllipticLaw
