module

public import EllipticLaw.Section4.OrderedImageHistories
public import EllipticLaw.Section4.FiniteReferenceMaps

/-! # An entropy bound from an actual sequential reference sampler -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {Ω ι β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]

theorem sequential_reference_entropy_bound (P : FiniteLaw Ω) (f : Ω → ι → β)
    (K : ι → Finset β → FiniteLaw β) (L : List ι) (used : Finset β)
    (hinj : Function.Injective (fun ω => orderedImageHistory (f ω) L))
    (hsupport : ∀ ω, P.mass ω ≠ 0 →
      0 < (sequentialImageLaw K L used).mass (orderedImageHistory (f ω) L)) :
    P.entropy ≤ ∑ ω, P.mass ω * sequentialImageCost K (f ω) L used := by
  have hh := P.entropy_le_reference_map (sequentialImageLaw K L used)
    (fun ω => orderedImageHistory (f ω) L) hinj (fun ω hω => (hsupport ω hω).ne')
  have he : -(∑ ω, P.mass ω * Real.log ((sequentialImageLaw K L used).mass
        (orderedImageHistory (f ω) L))) = ∑ ω, P.mass ω * sequentialImageCost K (f ω) L used := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : P.mass ω = 0
    · simp only [hω, zero_mul, neg_zero]
    · rw [sequentialImageCost_eq_neg_log K (f ω) L used (hsupport ω hω)]
      ring
  rwa [he] at hh

end EllipticLaw.Section4
