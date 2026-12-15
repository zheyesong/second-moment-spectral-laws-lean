module

public import EllipticLaw.Appendix.StarPointwiseDifferences
public import EllipticLaw.Appendix.ApproximationDistance

/-! # Appendix A.4: laws on the same star supports with common centering -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

/-- The moment hypotheses needed for coefficient-level star transport.
The real coordinate spaces and the maps `U,V` are fixed by `P,D`. -/
structure StarSupportLaw (P : PairLaw) (D : DiagonalLaw) where
  pairMeasure : Measure (Coordinates P.dim)
  diagonalMeasure : Measure (Coordinates D.dim)
  pairProbability : IsProbabilityMeasure pairMeasure
  diagonalProbability : IsProbabilityMeasure diagonalMeasure
  pairCoordinates_memLp : MemLp (fun x : Coordinates P.dim => x) 2 pairMeasure
  diagonalCoordinates_memLp : MemLp (fun x : Coordinates D.dim => x) 2 diagonalMeasure
  pairCoordinates_centered : (∫ x : Coordinates P.dim, x ∂pairMeasure) = 0
  diagonalCoordinates_centered : (∫ x : Coordinates D.dim, x ∂diagonalMeasure) = 0
  centeredProduct_memLp : MemLp (fun x => P.U x * P.V x - P.tau) 2 pairMeasure
  centeredProduct_centered : (∫ x, P.U x * P.V x - P.tau ∂pairMeasure) = 0
  variance_U : (∫ x, ‖P.U x‖ ^ 2 ∂pairMeasure) = 1
  variance_V : (∫ x, ‖P.V x‖ ^ 2 ∂pairMeasure) = 1
  diagonal_variance : (∫ x, ‖D.label x‖ ^ 2 ∂diagonalMeasure) = 1

attribute [instance] StarSupportLaw.pairProbability StarSupportLaw.diagonalProbability

def originalStarSupportLaw (P : PairLaw) (D : DiagonalLaw) : StarSupportLaw P D where
  pairMeasure := P.law
  diagonalMeasure := D.law
  pairProbability := P.probability
  diagonalProbability := D.probability
  pairCoordinates_memLp := P.memLp_coordinates
  diagonalCoordinates_memLp := D.memLp_coordinates
  pairCoordinates_centered := P.centered_coordinates
  diagonalCoordinates_centered := D.centered_coordinates
  centeredProduct_memLp := P.memLp_centeredProduct
  centeredProduct_centered := P.centeredProduct_mean
  variance_U := P.variance_U
  variance_V := P.variance_V
  diagonal_variance := D.variance

def boundedStarSupportLaw (P : PairLaw) (D : DiagonalLaw) (n : ℕ) : StarSupportLaw P D where
  pairMeasure := (P.boundedApproximation n).law
  diagonalMeasure := (D.boundedApproximation n).law
  pairProbability := (P.boundedApproximation n).probability
  diagonalProbability := (D.boundedApproximation n).probability
  pairCoordinates_memLp := (P.boundedApproximation n).memLp_coordinates
  diagonalCoordinates_memLp := (D.boundedApproximation n).memLp_coordinates
  pairCoordinates_centered := (P.boundedApproximation n).centered_coordinates
  diagonalCoordinates_centered := (D.boundedApproximation n).centered_coordinates
  centeredProduct_memLp := by
    simpa only [P.boundedApproximation_U, P.boundedApproximation_V, P.boundedApproximation_tau] using!
      (P.boundedApproximation n).memLp_centeredProduct
  centeredProduct_centered := by
    simpa only [P.boundedApproximation_U, P.boundedApproximation_V, P.boundedApproximation_tau] using!
      (P.boundedApproximation n).centeredProduct_mean

  variance_U := (P.boundedApproximation n).variance_U
  variance_V := (P.boundedApproximation n).variance_V
  diagonal_variance := (D.boundedApproximation n).variance

/-- A coupling of every original block with a second law on the same real supports. -/
structure StarSupportCoupling (P : PairLaw) (D : DiagonalLaw) where
  target : StarSupportLaw P D
  pairCoupling : Measure (Coordinates P.dim × Coordinates P.dim)
  diagonalCoupling : Measure (Coordinates D.dim × Coordinates D.dim)
  pair_fst : Measure.map Prod.fst pairCoupling = P.law
  pair_snd : Measure.map Prod.snd pairCoupling = target.pairMeasure
  diagonal_fst : Measure.map Prod.fst diagonalCoupling = D.law
  diagonal_snd : Measure.map Prod.snd diagonalCoupling = target.diagonalMeasure

instance StarSupportCoupling.pair_probability (P : PairLaw) (D : DiagonalLaw) (C : StarSupportCoupling P D) :
    IsProbabilityMeasure C.pairCoupling := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [C.pair_fst]
  infer_instance

instance StarSupportCoupling.diagonal_probability (P : PairLaw) (D : DiagonalLaw) (C : StarSupportCoupling P D) :
    IsProbabilityMeasure C.diagonalCoupling := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
  rw [C.diagonal_fst]
  infer_instance

def boundedStarSupportCoupling (P : PairLaw) (D : DiagonalLaw) (n : ℕ) : StarSupportCoupling P D where
  target := boundedStarSupportLaw P D n
  pairCoupling := P.boundedApproximationCoupling n
  diagonalCoupling := D.boundedApproximationCoupling n
  pair_fst := P.boundedApproximationCoupling_fst n
  pair_snd := P.boundedApproximationCoupling_snd n
  diagonal_fst := D.boundedApproximationCoupling_fst n
  diagonal_snd := D.boundedApproximationCoupling_snd n

end EllipticLaw
