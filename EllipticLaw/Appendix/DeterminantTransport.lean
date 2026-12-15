module

public import EllipticLaw.Appendix.ProductCouplingTransport
public import EllipticLaw.Appendix.OwnedStarLogTransport

/-! # Proposition 3.6: the global normalized matrix transport from A.3 small balls

The small-ball estimates for the original and target star laws are explicit
hypotheses. The actual coupled matrix comparison and its dimension cancellation
are proved, with the same exponent 1/49 as in the paper.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

abbrev CoupledOwnedStars (P : PairLaw) (D : DiagonalLaw) (n : ℕ) :=
  Fin n → ((b : Option (Fin n)) → coupledStarBlockCoordinates (P := P) (D := D) b)

def coupledOwnedStarMeasure {P : PairLaw} {D : DiagonalLaw} (C : StarSupportCoupling P D) (n : ℕ) :
    Measure (CoupledOwnedStars P D n) := Measure.pi (fun _ => coupledStarMeasure C (Fin n))

instance coupledOwnedStarMeasure_probability {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) : IsProbabilityMeasure (coupledOwnedStarMeasure C n) := by
  unfold coupledOwnedStarMeasure
  infer_instance

def coupledOwnedStarsLeft {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledOwnedStars P D n) : IndependentStars P D n := fun i => coupledStarLeft (x i)

def coupledOwnedStarsRight {P : PairLaw} {D : DiagonalLaw} {n : ℕ}
    (x : CoupledOwnedStars P D n) : IndependentStars P D n := fun i => coupledStarRight (x i)

instance StarSupportLaw.starMeasure_probability {P : PairLaw} {D : DiagonalLaw}
    (L : StarSupportLaw P D) (ι : Type*) [Fintype ι] : IsProbabilityMeasure (L.starMeasure ι) := by
  unfold StarSupportLaw.starMeasure
  infer_instance

theorem coupledOwnedStarsLeft_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving coupledOwnedStarsLeft (coupledOwnedStarMeasure C n) (independentStarMeasure P D n) :=
  measurePreserving_pi _ _ (fun _ => coupledStarLeft_measurePreserving C (Fin n))

theorem coupledOwnedStarsRight_measurePreserving {P : PairLaw} {D : DiagonalLaw}
    (C : StarSupportCoupling P D) (n : ℕ) :
    MeasurePreserving coupledOwnedStarsRight (coupledOwnedStarMeasure C n)
      (Measure.pi (fun _ : Fin n => C.target.starMeasure (Fin n))) :=
  measurePreserving_pi _ _ (fun _ => coupledStarRight_measurePreserving C (Fin n))

theorem determinant_transport_of_star_smallBall (P : PairLaw) (D : DiagonalLaw)
    (C : StarSupportCoupling P D) (A : ℝ) (hA : 0 ≤ A)
    (hd : C.pairDistance + C.diagonalDistance ≤ 1)
    (hSf : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (starMeasure P D (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (hSg : ∀ (n : ℕ) (c : StarFeatureIndex (Fin n) P.dim D.dim → ℂ), c ≠ 0 →
      HasPowerSmallBall (C.target.starMeasure (Fin n))
        (fun ω => starPolynomialEval P D c ω / (starPaperM P D c : ℂ)) A (1 / 48))
    (n : ℕ) (hn : 0 < n) (S : Profile (Fin n)) (z : ℂ) :
    let U := fun x => normalizedLogDet
      (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsRight x))) z
    let V := fun x => normalizedLogDet
      (reciprocalMatrix P D S (assembleOwnedStars P D (coupledOwnedStarsLeft x))) z
    Integrable (fun x => |U x - V x|) (coupledOwnedStarMeasure C n) ∧
      (∫ x, |U x - V x| ∂coupledOwnedStarMeasure C n) ≤
        (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
          (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ) := by
  intro U V
  let F : IndependentStars P D n → ℝ := fun x => Real.log ‖characteristicDeterminant
    (reciprocalMatrix P D S (assembleOwnedStars P D x)) z‖
  let B := (Real.sqrt (starTransportSquareConstant P D) + 96 * A) *
    (C.pairDistance + C.diagonalDistance) ^ (1 / 49 : ℝ)
  have hF : Measurable F := ((reciprocalDeterminant_continuous P D S z).measurable.norm.log).comp
    (assembleOwnedStars_measurable P D n)
  have hh := finite_product_coupling_transport (fun _ : Fin n => coupledStarMeasure C (Fin n))
    (fun _ => coupledStarLeft) (fun _ => coupledStarRight)
    (fun _ => (coupledStarLeft_measurePreserving C (Fin n)).measurable)
    (fun _ => (coupledStarRight_measurePreserving C (Fin n)).measurable) hF B
    (fun i x => ownedStar_log_transport_of_smallBall P D C A hA hd hSf hSg n S i z x)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have heq (x : CoupledOwnedStars P D n) : |U x - V x| =
      |F (coupledOwnedStarsRight x) - F (coupledOwnedStarsLeft x)| / (n : ℝ) := by
    dsimp only [U, V, normalizedLogDet]
    rw [Fintype.card_fin, ← sub_div, abs_div, abs_of_pos hnr]
  simp_rw [heq]
  refine ⟨hh.1.div_const _, ?_⟩
  rw [integral_div]
  calc
    _ ≤ ((n : ℝ) * B) / n := div_le_div_of_nonneg_right hh.2 hnr.le
    _ = B := by field_simp

end EllipticLaw
