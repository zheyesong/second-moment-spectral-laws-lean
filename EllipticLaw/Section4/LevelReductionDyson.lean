module

public import EllipticLaw.Section4.FiniteRadialDysonPressure

/-! # Ordered-level reduction by balanced flow cancellation -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem admissible_strict_level_zero {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (f : ι → ℝ) (hOrder : ∀ i j, S i j ≠ 0 → f i ≤ f j) (i j : ι) (hStrict : f i < f j) : x i j = 0 := by
  have hTerm (i j : ι) : 0 ≤ x i j * (f j - f i) := by
    by_cases hz : x i j = 0
    · simp only [hz, zero_mul, le_refl]
    · have hs : S i j ≠ 0 := fun hs => hz (hx.supported i j hs)
      exact mul_nonneg (hx.nonneg i j) (sub_nonneg.mpr (hOrder i j hs))
  have hZero := balanced_gauge_cancellation x hx.balanced f
  have h₁ := Finset.single_le_sum (s := Finset.univ)
    (f := fun k => x i k * (f k - f i)) (fun k _ => hTerm i k) (Finset.mem_univ j)
  have h₂ := Finset.single_le_sum (s := Finset.univ)
    (f := fun k => ∑ l, x k l * (f l - f k))
    (fun k _ => Finset.sum_nonneg (fun l _ => hTerm k l)) (Finset.mem_univ i)
  have hp : x i j * (f j - f i) = 0 := le_antisymm (h₁.trans (h₂.trans_eq hZero)) (hTerm i j)
  exact (mul_eq_zero.mp hp).resolve_right (sub_pos.mpr hStrict).ne'

def levelProfile (S : Profile ι) (f : ι → ℝ) : Profile ι :=
  fun i j => if f i = f j then S i j else 0

theorem levelProfile_nonneg (S : Profile ι) (f : ι → ℝ) (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ levelProfile S f i j := by
  intro i j
  unfold levelProfile
  split_ifs
  · exact hS i j
  · exact le_rfl

theorem admissible_levelProfile_iff (S x : Profile ι) (f : ι → ℝ)
    (hOrder : ∀ i j, S i j ≠ 0 → f i ≤ f j) :
    AdmissibleEdgeProfile (levelProfile S f) x ↔ AdmissibleEdgeProfile S x := by
  constructor
  · intro hx
    exact { hx with supported := fun i j hij => hx.supported i j (by simp only [levelProfile, hij, ite_self]) }
  · intro hx
    refine { hx with supported := ?_ }
    intro i j hij
    by_cases he : f i = f j
    · have hs : S i j = 0 := by simpa only [levelProfile, if_pos he] using! hij
      exact hx.supported i j hs
    · by_cases hs : S i j = 0
      · exact hx.supported i j hs
      · exact admissible_strict_level_zero hx f hOrder i j (lt_of_le_of_ne (hOrder i j hs) he)

theorem edgeVariationalFunctional_levelProfile {S x : Profile ι} (hx : AdmissibleEdgeProfile S x)
    (q f : ι → ℝ) (hOrder : ∀ i j, S i j ≠ 0 → f i ≤ f j) :
    edgeVariationalFunctional (levelProfile S f) q x = edgeVariationalFunctional S q x := by
  have hxL := (admissible_levelProfile_iff S x f hOrder).mpr hx
  have hEntry (i j : ι) : x i j * Real.log (levelProfile S f i j) = x i j * Real.log (S i j) := by
    by_cases he : f i = f j
    · simp only [levelProfile, if_pos he]
    · have hz : x i j = 0 := hxL.supported i j (by simp only [levelProfile, if_neg he])
      simp only [hz, zero_mul]
  unfold edgeVariationalFunctional
  simp_rw [hEntry]

theorem zeroHeightDysonPotential_levelProfile (S : Profile ι) (q f : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hOrder : ∀ i j, S i j ≠ 0 → f i ≤ f j) :
    zeroHeightDysonPotential (levelProfile S f) q (levelProfile_nonneg S f hS) hq =
      zeroHeightDysonPotential S q hS hq := by
  apply le_antisymm
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer (levelProfile S f) q (levelProfile_nonneg S f hS) hq
    have hxS := (admissible_levelProfile_iff S x f hOrder).mp hx
    rw [← he, edgeVariationalFunctional_levelProfile hxS q f hOrder]
    exact zeroHeightDysonPotential_variational_upper hS hq hxS
  · obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
    rw [← he, ← edgeVariationalFunctional_levelProfile hx q f hOrder]
    exact zeroHeightDysonPotential_variational_upper (levelProfile_nonneg S f hS) hq
      ((admissible_levelProfile_iff S x f hOrder).mpr hx)

theorem zeroHeightDysonPotential_eq_log_of_strict_levels (S : Profile ι) (q f : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 < q i)
    (hOrder : ∀ i j, S i j ≠ 0 → f i < f j) :
    zeroHeightDysonPotential S q hS hq = ∑ i, Real.log (q i) := by
  obtain ⟨x, hx, he⟩ := exists_zeroHeightDyson_variational_optimizer S q hS hq
  have hZero : x = (fun _ _ => 0) := by
    funext i j
    by_cases hs : S i j = 0
    · exact hx.supported i j hs
    · exact admissible_strict_level_zero hx f (fun k l h => (hOrder k l h).le) i j (hOrder i j hs)
  rw [← he, hZero, edgeVariationalFunctional_zero]

end EllipticLaw.Section4
