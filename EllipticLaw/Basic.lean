module

public import Mathlib

/-!
# Basic objects for Section 3

The dimension-zero case is allowed in finite identities. Normalized asymptotic
statements use dimension `n + 1`, so division by the dimension is never singular.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Filter MeasureTheory

namespace EllipticLaw

abbrev Profile (ι : Type*) := Matrix ι ι ℝ

/-- The variance-profile hypotheses used in Section 3. -/
structure SymmetricStochastic {ι : Type*} [Fintype ι] (S : Profile ι) : Prop where
  nonneg : ∀ i j, 0 ≤ S i j
  symmetric : ∀ i j, S i j = S j i
  row_sum : ∀ i, ∑ j, S i j = 1

theorem SymmetricStochastic.col_sum {ι : Type*} [Fintype ι]
    {S : Profile ι} (hS : SymmetricStochastic S) (j : ι) : ∑ i, S i j = 1 := by
  simpa only [hS.symmetric] using hS.row_sum j

/-- `D_N(z)` from the beginning of Section 3. -/
def characteristicDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) : ℂ :=
  Matrix.det (Matrix.scalar ι z - A)

/-- `u_N(z)`. The probability model is kept outside this deterministic definition. -/
def normalizedLogDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) : ℝ :=
  Real.log ‖characteristicDeterminant A z‖ / Fintype.card ι

def secondMoment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (A : Ω → Matrix ι ι ℂ) (z : ℂ) : ℝ :=
  ∫ ω, ‖characteristicDeterminant (A ω) z‖ ^ 2 ∂μ

def fourthMoment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (A : Ω → Matrix ι ι ℂ) (z : ℂ) : ℝ :=
  ∫ ω, ‖characteristicDeterminant (A ω) z‖ ^ 4 ∂μ

def pressure (dimension : ℕ) (M : ℝ) : ℝ := Real.log M / (2 * dimension)

def momentRatio (dimension : ℕ) (M F : ℝ) : ℝ :=
  Real.log (F / M ^ 2) / dimension

/-- The closed focal segment `K_ρ`, represented as a subset of the complex plane. -/
def focalSegment (ρ : ℝ) : Set ℂ :=
  {z | z.im = 0 ∧ -(2 * Real.sqrt ρ) ≤ z.re ∧ z.re ≤ 2 * Real.sqrt ρ}

/-- The interior of the horizontal ellipse. Only `0 ≤ ρ < 1` is used later. -/
def ellipse (ρ : ℝ) : Set ℂ :=
  {z | z.re ^ 2 / (1 + ρ) ^ 2 + z.im ^ 2 / (1 - ρ) ^ 2 < 1}

def interiorPotential (ρ : ℝ) (z : ℂ) : ℝ :=
  (z.re ^ 2 / (1 + ρ) + z.im ^ 2 / (1 - ρ) - 1) / 2

/-- The matching-complement fraction used in Lemma 3.4 / Appendix A.2. -/
def samplingFraction (ρ : ℝ) (z : ℂ) : ℝ :=
  z.re ^ 2 / (1 + ρ) ^ 2 + z.im ^ 2 / (1 - ρ) ^ 2

theorem samplingFraction_nonneg (ρ : ℝ) (z : ℂ) : 0 ≤ samplingFraction ρ z := by
  exact add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem samplingFraction_lt_one {ρ : ℝ} {z : ℂ} (hz : z ∈ ellipse ρ) :
    samplingFraction ρ z < 1 := hz

theorem samplingFraction_pos {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {z : ℂ} (hz : z ≠ 0) : 0 < samplingFraction ρ z := by
  have ha : 0 < (1 + ρ) ^ 2 := sq_pos_of_pos (by linarith)
  have hb : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
  have h : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Complex.ext h.1 h.2)
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero h) ha)
      (div_nonneg (sq_nonneg _) (le_of_lt hb))
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (le_of_lt ha))
      (div_pos (sq_pos_of_ne_zero h) hb)

end EllipticLaw
