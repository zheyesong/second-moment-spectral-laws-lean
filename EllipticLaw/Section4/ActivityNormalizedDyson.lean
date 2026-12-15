module

public import EllipticLaw.Section4.EdgeFunctionalBetheComparison

/-! # Exact row/activity normalization from the finite variational principle -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def activityNormalizeProfile (S : Profile ι) (q : ι → ℝ) : Profile ι := fun i j => S i j / q i

theorem admissible_activityNormalize_iff (S x : Profile ι) (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    AdmissibleEdgeProfile (activityNormalizeProfile S q) x ↔ AdmissibleEdgeProfile S x := by
  constructor
  · intro hx
    exact { hx with supported := fun i j hij => hx.supported i j (by simp only [activityNormalizeProfile, hij, zero_div]) }
  · intro hx
    refine { hx with supported := ?_ }
    intro i j hij
    exact hx.supported i j ((div_eq_zero_iff.mp hij).resolve_right (hq i).ne')

theorem edgeVariationalFunctional_activityNormalize {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    edgeVariationalFunctional S q x = (∑ i, Real.log (q i)) +
      edgeVariationalFunctional (activityNormalizeProfile S q) (fun _ => 1) x := by
  have hEntry (i j : ι) : x i j * Real.log (S i j / q i) =
      x i j * Real.log (S i j) - x i j * Real.log (q i) := by
    by_cases hs : S i j = 0
    · simp only [hx.supported i j hs, zero_mul, sub_self]
    · rw [Real.log_div hs (hq i).ne']
      ring
  have hRow : (∑ i, ∑ j, x i j * Real.log (q i)) = ∑ i, (∑ j, x i j) * Real.log (q i) := by
    simp only [Finset.sum_mul]
  unfold edgeVariationalFunctional activityNormalizeProfile
  simp_rw [hEntry]
  simp only [Real.log_one, mul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_sub_distrib, sub_mul, one_mul]
  rw [hRow]
  ring

theorem zeroHeightDysonPotential_activityNormalize (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i) :
    zeroHeightDysonPotential S q hS hq = (∑ i, Real.log (q i)) +
      zeroHeightDysonPotential (activityNormalizeProfile S q) (fun _ => 1)
        (fun i j => div_nonneg (hS i j) (hq i).le) (fun _ => zero_lt_one) := by
  let hNorm := fun i j => div_nonneg (hS i j) (hq i).le
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
    rw [← he, edgeVariationalFunctional_activityNormalize hx q hq]
    exact add_le_add (le_refl _) (zeroHeightDysonPotential_variational_upper hNorm (fun _ => zero_lt_one)
      ((admissible_activityNormalize_iff S x q hq).mpr hx))
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer (activityNormalizeProfile S q)
      (fun _ => 1) hNorm (fun _ => zero_lt_one)
    have hxS := (admissible_activityNormalize_iff S x q hq).mp hx
    rw [← he, ← edgeVariationalFunctional_activityNormalize hxS q hq]
    exact zeroHeightDysonPotential_variational_upper hS hq hxS

end EllipticLaw.Section4
