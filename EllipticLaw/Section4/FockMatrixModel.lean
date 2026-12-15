module

public import EllipticLaw.Basic

public import EllipticLaw.Section4.CircularWickMoments
public import EllipticLaw.Section4.MatrixTracialState

/-! # The concrete profile matrix and its regularized trace-log potential

The entries are the constructed Fock circular operators in their closed C-star
algebra, equipped with the proved faithful tracial vacuum state. This defines
the actual regularized operator expression. Its Dyson identity and its Brown
measure are subsequent obligations, not hypotheses hidden in the definitions.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {κ : Type*} [DecidableEq κ]

instance fockCircularCStar_order : PartialOrder (fockCircularCStarAlgebra κ) :=
  CStarAlgebra.spectralOrder _

instance fockCircularCStar_starOrderedRing : StarOrderedRing (fockCircularCStarAlgebra κ) :=
  CStarAlgebra.spectralOrderedRing _

def fockCircularGenerator (k : κ) : fockCircularCStarAlgebra κ :=
  ⟨fockCircular k, (StarSubalgebra.le_topologicalClosure (fockCircularPolynomialAlgebra κ))
    (StarAlgebra.subset_adjoin ℂ (Set.range fockCircular) (Set.mem_range_self k))⟩

theorem fockCircularGenerator_coe (k : κ) :
    (fockCircularGenerator k : CircularFockSpace κ →L[ℂ] CircularFockSpace κ) = fockCircular k := rfl

theorem fockCircularGenerator_centered (k : κ) :
    fockCircularCStarState κ (fockCircularGenerator k) = 0 := fockCircular_centered k

theorem fockCircularGenerator_star_covariance (i j : κ) :
    fockCircularCStarState κ (star (fockCircularGenerator i) * fockCircularGenerator j) =
      if i = j then 1 else 0 := fockCircular_adjoint_covariance i j

theorem fockCircularGenerator_covariance_star (i j : κ) :
    fockCircularCStarState κ (fockCircularGenerator i * star (fockCircularGenerator j)) =
      if i = j then 1 else 0 := fockCircular_covariance_adjoint i j

theorem fockCircularGenerator_covariance (i j : κ) :
    fockCircularCStarState κ (fockCircularGenerator i * fockCircularGenerator j) = 0 :=
  fockCircular_covariance i j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev FockProfileAlgebra (ι : Type*) [DecidableEq ι] := fockCircularCStarAlgebra (ι × ι)
abbrev FockProfileMatrixAlgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  CStarMatrix ι ι (FockProfileAlgebra ι)

def fockProfileMatrix (S : Profile ι) : FockProfileMatrixAlgebra ι :=
  CStarMatrix.ofMatrix fun i j => (Real.sqrt (S i j) : ℂ) • fockCircularGenerator (i,j)

def fockDiagonalMatrix (a : ι → ℂ) : FockProfileMatrixAlgebra ι :=
  CStarMatrix.ofMatrix (Matrix.diagonal (fun i => algebraMap ℂ (FockProfileAlgebra ι) (a i)))

def fockDeformedMatrix (S : Profile ι) (a : ι → ℂ) : FockProfileMatrixAlgebra ι :=
  fockDiagonalMatrix a + fockProfileMatrix S

def fockNormalizedMatrixTrace : FockProfileMatrixAlgebra ι →L[ℂ] ℂ :=
  matrixTraceState (fockCircularCStarState (ι × ι))

theorem fockNormalizedMatrixTrace_one :
    fockNormalizedMatrixTrace (1 : FockProfileMatrixAlgebra ι) = 1 := by
  rw [fockNormalizedMatrixTrace, matrixTraceState_one, fockCircularCStarState_one]

theorem fockNormalizedMatrixTrace_tracial (X Y : FockProfileMatrixAlgebra ι) :
    fockNormalizedMatrixTrace (X * Y) = fockNormalizedMatrixTrace (Y * X) :=
  matrixTraceState_tracial _ fockCircularCStarState_tracial X Y

theorem fockNormalizedMatrixTrace_star_mul_re_nonneg (X : FockProfileMatrixAlgebra ι) :
    0 ≤ (fockNormalizedMatrixTrace (star X * X)).re :=
  matrixTraceState_star_mul_re_nonneg _ fockCircularCStarState_star_mul_nonneg X

def fockRegularizedSquaredModulus (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) :
    FockProfileMatrixAlgebra ι :=
  let Y := fockDeformedMatrix S a - algebraMap ℂ (FockProfileMatrixAlgebra ι) z
  Y * star Y + (η ^ 2) • 1

/-- The literal regularized operator trace-log from Section 4, using real CFC. -/
def fockRegularizedLogPotential (S : Profile ι) (a : ι → ℂ) (η : ℝ) (z : ℂ) : ℝ :=
  (fockNormalizedMatrixTrace (cfc Real.log (fockRegularizedSquaredModulus S a η z))).re / 2

end EllipticLaw.Section4
