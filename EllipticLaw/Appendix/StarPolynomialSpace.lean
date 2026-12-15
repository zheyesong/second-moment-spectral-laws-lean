module

public import EllipticLaw.Appendix.CovariancePreservation
public import EllipticLaw.Appendix.StarBilinear

/-! # Appendix A.3: the exact finite feature space of restricted star polynomials -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

inductive StarFeatureIndex (ι : Type*) [Fintype ι] [LinearOrder ι] (d d0 : ℕ) where
  | constant
  | diagonal (i : Fin d0)
  | linear (j : ι) (i : Fin d)
  | within (j : ι)
  | cross (e : OrderedEdge ι) (i k : Fin d)
  deriving Fintype, DecidableEq

abbrev StarCoordinates (P : PairLaw) (D : DiagonalLaw) (ι : Type*) :=
  Coordinates D.dim × (ι → Coordinates P.dim)

def starFeatureValue (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : StarFeatureIndex ι P.dim D.dim) (ω : StarCoordinates P D ι) : ℂ :=
  match f with
  | .constant => 1
  | .diagonal i => (ω.1 i : ℂ)
  | .linear j i => (ω.2 j i : ℂ)
  | .within j => P.U (ω.2 j) * P.V (ω.2 j) - P.tau
  | .cross e i k => (ω.2 e.1.1 i : ℂ) * (ω.2 e.1.2 k : ℂ)

variable (P : PairLaw) (D : DiagonalLaw) {ι : Type*} [Fintype ι] [LinearOrder ι]

set_option backward.isDefEq.respectTransparency false

def starPolynomialEval (c : StarFeatureIndex ι P.dim D.dim → ℂ) (ω : StarCoordinates P D ι) : ℂ :=
  ∑ f, c f * starFeatureValue P D f ω

def starPolynomialMap : (StarFeatureIndex ι P.dim D.dim → ℂ) →ₗ[ℂ] (StarCoordinates P D ι → ℂ) where
  toFun := starPolynomialEval P D
  map_add' c b := by
    funext ω
    simp only [starPolynomialEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext ω
    simp only [starPolynomialEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

def restrictedStarSpace : Submodule ℂ (StarCoordinates P D ι → ℂ) := (starPolynomialMap P D).range

theorem starFeature_mem (f : StarFeatureIndex ι P.dim D.dim) :
    starFeatureValue P D f ∈ restrictedStarSpace P D := by
  refine ⟨Pi.single f 1, ?_⟩
  funext ω
  simp [starPolynomialMap, starPolynomialEval, Pi.single_apply]

theorem restrictedStar_constant_mem (c : ℂ) : (fun _ : StarCoordinates P D ι => c) ∈ restrictedStarSpace P D := by
  have h := (restrictedStarSpace P D).smul_mem c (starFeature_mem P D (.constant : StarFeatureIndex ι P.dim D.dim))
  have he : c • starFeatureValue P D (.constant : StarFeatureIndex ι P.dim D.dim) =
      (fun _ : StarCoordinates P D ι => c) := by
    funext ω
    simp [starFeatureValue]
  rw [he] at h
  exact h

theorem restrictedStar_add_mem {f g : StarCoordinates P D ι → ℂ}
    (hf : f ∈ restrictedStarSpace P D) (hg : g ∈ restrictedStarSpace P D) :
    (fun ω => f ω + g ω) ∈ restrictedStarSpace P D := (restrictedStarSpace P D).add_mem hf hg

theorem restrictedStar_smul_mem (c : ℂ) {f : StarCoordinates P D ι → ℂ}
    (hf : f ∈ restrictedStarSpace P D) : (fun ω => c * f ω) ∈ restrictedStarSpace P D :=
  (restrictedStarSpace P D).smul_mem c hf

theorem restrictedStar_sum_mem {α : Type*} (s : Finset α) (f : α → StarCoordinates P D ι → ℂ)
    (hf : ∀ i ∈ s, f i ∈ restrictedStarSpace P D) :
    (fun ω => ∑ i ∈ s, f i ω) ∈ restrictedStarSpace P D := by
  have h := (restrictedStarSpace P D).sum_mem hf
  have he : (∑ i ∈ s, f i) = (fun ω => ∑ i ∈ s, f i ω) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he] at h
  exact h

theorem restrictedStarSpace_representation {f : StarCoordinates P D ι → ℂ}
    (hf : f ∈ restrictedStarSpace P D) :
    ∃ c : StarFeatureIndex ι P.dim D.dim → ℂ, ∀ ω, f ω = starPolynomialEval P D c ω := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun ω => (congrArg (fun g : StarCoordinates P D ι → ℂ => g ω) hc).symm⟩

end EllipticLaw
