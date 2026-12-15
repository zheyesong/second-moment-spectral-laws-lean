module

public import EllipticLaw.Section4.ActivityNormalizedDyson

/-! # Diagonal similarity invariance of the finite zero-height Dyson potential -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalSimilarityProfile (S : Profile ι) (v : ι → ℝ) : Profile ι :=
  fun i j => S i j * v j / v i

theorem admissible_diagonalSimilarity_iff (S x : Profile ι) (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    AdmissibleEdgeProfile (diagonalSimilarityProfile S v) x ↔ AdmissibleEdgeProfile S x := by
  constructor
  · intro hx
    exact { hx with supported := fun i j hij => hx.supported i j (by
      simp only [diagonalSimilarityProfile, hij, zero_mul, zero_div]) }
  · intro hx
    refine { hx with supported := ?_ }
    intro i j hij
    have hm : S i j * v j = 0 := (div_eq_zero_iff.mp hij).resolve_right (hv i).ne'
    exact hx.supported i j ((mul_eq_zero.mp hm).resolve_right (hv j).ne')

theorem edgeVariationalFunctional_diagonalSimilarity {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (q v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    edgeVariationalFunctional (diagonalSimilarityProfile S v) q x = edgeVariationalFunctional S q x := by
  unfold edgeVariationalFunctional diagonalSimilarityProfile
  rw [balanced_edge_log_gauge hx v hv]

theorem zeroHeightDysonPotential_diagonalSimilarity (S : Profile ι) (q v : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) (hv : ∀ i, 0 < v i) :
    zeroHeightDysonPotential (diagonalSimilarityProfile S v) q
      (fun i j => div_nonneg (mul_nonneg (hS i j) (hv j).le) (hv i).le) hq =
      zeroHeightDysonPotential S q hS hq := by
  let hSim := fun i j => div_nonneg (mul_nonneg (hS i j) (hv j).le) (hv i).le
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer (diagonalSimilarityProfile S v) q hSim hq
    have hxS := (admissible_diagonalSimilarity_iff S x v hv).mp hx
    rw [← he, edgeVariationalFunctional_diagonalSimilarity hxS q v hv]
    exact zeroHeightDysonPotential_variational_upper hS hq hxS
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
    rw [← he, ← edgeVariationalFunctional_diagonalSimilarity hx q v hv]
    exact zeroHeightDysonPotential_variational_upper hSim hq ((admissible_diagonalSimilarity_iff S x v hv).mpr hx)

end EllipticLaw.Section4
