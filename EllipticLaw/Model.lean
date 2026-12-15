module

public import EllipticLaw.Basic

/-!
# A concrete probability model for Theorem 1.2

The real support coordinates are Euclidean spaces of dimension at most four
(pairs) or two (diagonal labels). Faithful real-linear maps identify them with
the supports in the paper. Domination by a finite multiple of volume expresses
the bounded-density assumption without postulating an unspecified density.

All dimensions of random matrices are `n + 1`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate NNReal ENNReal
open MeasureTheory Filter

namespace EllipticLaw

abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure PairLaw where
  dim : ℕ
  dim_pos : 0 < dim
  dim_le_four : dim ≤ 4
  law : Measure (Coordinates dim)
  probability : IsProbabilityMeasure law
  U : Coordinates dim →ₗ[ℝ] ℂ
  V : Coordinates dim →ₗ[ℝ] ℂ
  faithful : Function.Injective (fun x => (U x, V x))
  bounded_density : ∃ C : ℝ≥0, law ≤ (C : ℝ≥0∞) • volume
  integrable_U : Integrable U law
  integrable_V : Integrable V law
  centered_U : (∫ x, U x ∂law) = 0
  centered_V : (∫ x, V x ∂law) = 0
  square_integrable_U : Integrable (fun x => ‖U x‖ ^ 2) law
  square_integrable_V : Integrable (fun x => ‖V x‖ ^ 2) law
  variance_U : (∫ x, ‖U x‖ ^ 2 ∂law) = 1
  variance_V : (∫ x, ‖V x‖ ^ 2 ∂law) = 1
  mixed_integrable : Integrable (fun x => ‖U x * V x‖ ^ 2) law
  tau_lt_one : ‖∫ x, U x * V x ∂law‖ < 1
  kappa_lt_one : ‖∫ x, U x * conj (V x) ∂law‖ < 1

attribute [instance] PairLaw.probability

def PairLaw.tau (P : PairLaw) : ℂ := ∫ x, P.U x * P.V x ∂P.law
def PairLaw.kappa (P : PairLaw) : ℂ := ∫ x, P.U x * conj (P.V x) ∂P.law
def PairLaw.rho (P : PairLaw) : ℝ := ‖P.tau‖

structure DiagonalLaw where
  dim : ℕ
  dim_pos : 0 < dim
  dim_le_two : dim ≤ 2
  law : Measure (Coordinates dim)
  probability : IsProbabilityMeasure law
  label : Coordinates dim →ₗ[ℝ] ℂ
  faithful : Function.Injective label
  bounded_density : ∃ C : ℝ≥0, law ≤ (C : ℝ≥0∞) • volume
  integrable_label : Integrable label law
  centered : (∫ x, label x ∂law) = 0
  square_integrable : Integrable (fun x => ‖label x‖ ^ 2) law
  variance : (∫ x, ‖label x‖ ^ 2 ∂law) = 1

attribute [instance] DiagonalLaw.probability

abbrev OrderedEdge (ι : Type*) [LT ι] := {e : ι × ι // e.1 < e.2}

abbrev UpperEdge (n : ℕ) := OrderedEdge (Fin n)

abbrev SampleSpace (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :=
  (Fin n → Coordinates D.dim) × (UpperEdge n → Coordinates P.dim)

/-- All diagonal labels and unordered pairs are independent by construction. -/
def sampleMeasure (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    Measure (SampleSpace P D n) :=
  (Measure.pi (fun _ : Fin n => D.law)).prod
    (Measure.pi (fun _ : UpperEdge n => P.law))

instance sampleMeasureProbability (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure P D n) := by
  unfold sampleMeasure
  infer_instance

def reciprocalMatrix (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (ω : SampleSpace P D n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (Real.sqrt (S i j) : ℂ) *
    if hij : i < j then P.U (ω.2 ⟨(i, j), hij⟩)
    else if hji : j < i then P.V (ω.2 ⟨(j, i), hji⟩)
    else D.label (ω.1 i)

structure ProfileSequence where
  S : (n : ℕ) → Profile (Fin (n + 1))
  stochastic : ∀ n, SymmetricStochastic (S n)
  epsilon : ℕ → ℝ
  entry_le : ∀ n i j, S n i j ≤ epsilon n
  vanishing : Tendsto epsilon atTop (nhds 0)

/-- The uniform measure on the horizontal ellipse, with its actual normalization. -/
def horizontalEllipticMeasure (ρ : ℝ) : Measure ℂ :=
  (volume (ellipse ρ))⁻¹ • volume.restrict (ellipse ρ)

def horizontalEllipticPotential (ρ : ℝ) (z : ℂ) : ℝ :=
  ∫ w, Real.log ‖z - w‖ ∂horizontalEllipticMeasure ρ

/-- Rotate the horizontal ellipse by half the argument of `τ`, as in Theorem 1.2. -/
def ellipticMeasure (τ : ℂ) : Measure ℂ :=
  Measure.map (fun z => Complex.exp (((τ.arg / 2 : ℝ) : ℂ) * Complex.I) * z)
    (horizontalEllipticMeasure ‖τ‖)

/-- Algebraic multiplicities are retained by summing over the multiset of roots. -/
def empiricalEigenvalueMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Measure ℂ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • (A.charpoly.roots.map (fun z => Measure.dirac z)).sum

@[simp] theorem reciprocalMatrix_zero (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) : reciprocalMatrix P D S 0 = 0 := by
  ext i j
  simp only [reciprocalMatrix]
  split_ifs <;> simp

/-- At zero noise the determinant equals `z^N`; hence it is not identically zero
on the real support when `z ≠ 0`, as used in the proof of Theorem 1.2. -/
theorem determinant_zero_noise (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) (z : ℂ) :
    characteristicDeterminant (reciprocalMatrix P D S 0) z = z ^ n := by
  simp [characteristicDeterminant, Matrix.scalar, Matrix.det_diagonal]

theorem determinant_zero_noise_ne_zero (P : PairLaw) (D : DiagonalLaw) {n : ℕ}
    (S : Profile (Fin n)) {z : ℂ} (hz : z ≠ 0) :
    characteristicDeterminant (reciprocalMatrix P D S 0) z ≠ 0 := by
  rw [determinant_zero_noise]
  exact pow_ne_zero _ hz

end EllipticLaw
