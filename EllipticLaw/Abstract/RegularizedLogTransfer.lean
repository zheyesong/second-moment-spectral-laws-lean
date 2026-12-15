module

public import EllipticLaw.Abstract.RegularizedStarMoments

/-! # Exact representation-independent regularized trace-log transfer -/

@[expose] public section
noncomputable section
namespace EllipticLaw.Abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]

theorem regularizedSquaredModulus_selfAdjoint (X : A) (η : ℝ) (z : ℂ) :
    IsSelfAdjoint (regularizedSquaredModulus X η z) := by
  let T := X - algebraMap ℂ A z
  change IsSelfAdjoint (T * star T + (η ^ 2) • (1 : A))
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (IsSelfAdjoint.mul_star_self T).add ((IsSelfAdjoint.all (η ^ 2)).algebraMap A)

theorem regularizedSquaredModulus_spectrum_lower (X : A) (η : ℝ) (z : ℂ)
    {t : ℝ} (ht : t ∈ spectrum ℝ (regularizedSquaredModulus X η z)) : η ^ 2 ≤ t := by
  have hLower : algebraMap ℝ A (η ^ 2) ≤ regularizedSquaredModulus X η z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact le_add_of_nonneg_left (mul_star_self_nonneg _)
  exact (algebraMap_le_iff_le_spectrum (R := ℝ)
    (regularizedSquaredModulus_selfAdjoint X η z)).mp hLower t ht

def regularizedLogPotential (φ : A →L[ℂ] ℂ) (X : A) (η : ℝ) (z : ℂ) : ℝ :=
  (φ (cfc Real.log (regularizedSquaredModulus X η z))).re / 2

theorem regularized_log_expectation_eq (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (X : A) (Y : B) (hLaw : SameStarMoments φ ψ X Y) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    φ (cfc Real.log (regularizedSquaredModulus X η z)) =
      ψ (cfc Real.log (regularizedSquaredModulus Y η z)) := by
  let Q := ‖regularizedSquaredModulus X η z‖ + ‖regularizedSquaredModulus Y η z‖ + η ^ 2 + 1
  have hSX : spectrum ℝ (regularizedSquaredModulus X η z) ⊆ Set.Icc (η ^ 2) Q := by
    intro t ht
    refine ⟨regularizedSquaredModulus_spectrum_lower X η z ht, ?_⟩
    have h := (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
    dsimp [Q]
    nlinarith [norm_nonneg (regularizedSquaredModulus Y η z), sq_nonneg η]
  have hSY : spectrum ℝ (regularizedSquaredModulus Y η z) ⊆ Set.Icc (η ^ 2) Q := by
    intro t ht
    refine ⟨regularizedSquaredModulus_spectrum_lower Y η z ht, ?_⟩
    have h := (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
    dsimp [Q]
    nlinarith [norm_nonneg (regularizedSquaredModulus X η z), sq_nonneg η]
  exact cfc_expectation_eq_of_moments φ ψ _ _
    (regularizedSquaredModulus_selfAdjoint X η z) (regularizedSquaredModulus_selfAdjoint Y η z)
    hSX hSY (regularizedSquaredModulus_moments_eq φ ψ X Y hLaw η z)
    Real.log (continuousOn_id.log (fun t ht => (lt_of_lt_of_le (sq_pos_of_pos hη) ht.1).ne'))

theorem regularizedLogPotential_eq (φ : A →L[ℂ] ℂ) (ψ : B →L[ℂ] ℂ)
    (X : A) (Y : B) (hLaw : SameStarMoments φ ψ X Y) {η : ℝ} (hη : 0 < η) (z : ℂ) :
    regularizedLogPotential φ X η z = regularizedLogPotential ψ Y η z := by
  unfold regularizedLogPotential
  rw [regularized_log_expectation_eq φ ψ X Y hLaw hη z]

end EllipticLaw.Abstract
