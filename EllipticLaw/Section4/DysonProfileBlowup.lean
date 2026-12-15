module

public import EllipticLaw.Section4.CanonicalDysonPotential
public import EllipticLaw.Section4.ZeroHeightDysonPotential
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! # Replicating a finite profile preserves its normalized Dyson potential

Each original site is replaced by equally weighted copies. This produces
arbitrarily diffuse profiles without changing the deterministic potential.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β]

def profileBlowup (S : Profile ι) (β : Type*) [Fintype β] : Profile (ι × β) :=
  Matrix.of fun i j => S i.1 j.1 / (Fintype.card β : ℝ)

theorem profileBlowup_nonneg {S : Profile ι} (hS : ∀ i j, 0 ≤ S i j) :
    ∀ i j, 0 ≤ profileBlowup S β i j := fun i j => div_nonneg (hS i.1 j.1) (Nat.cast_nonneg _)

theorem sum_product_div_card (f : ι → ℝ) :
    (∑ p : ι × β, f p.1 / (Fintype.card β : ℝ)) = ∑ i : ι, f i := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hn : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem profileBlowup_mul_lift (S : Profile ι) (v : ι → ℝ) (i : ι × β) :
    (∑ j : ι × β, profileBlowup S β i j * v j.1) = ∑ j : ι, S i.1 j * v j := by
  have he (j : ι × β) : profileBlowup S β i j * v j.1 =
      (S i.1 j.1 * v j.1) / (Fintype.card β : ℝ) := by
    change (S i.1 j.1 / (Fintype.card β : ℝ)) * v j.1 = _
    ring
  simp_rw [he]
  exact sum_product_div_card (ι := ι) (β := β) (fun j => S i.1 j * v j)

theorem profileBlowup_transpose_mul_lift (S : Profile ι) (u : ι → ℝ) (i : ι × β) :
    (∑ j : ι × β, profileBlowup S β j i * u j.1) = ∑ j : ι, S j i.1 * u j := by
  have he (j : ι × β) : profileBlowup S β j i * u j.1 =
      (S j.1 i.1 * u j.1) / (Fintype.card β : ℝ) := by
    change (S j.1 i.1 / (Fintype.card β : ℝ)) * u j.1 = _
    ring
  simp_rw [he]
  exact sum_product_div_card (ι := ι) (β := β) (fun j => S j i.1 * u j)

theorem dysonG_profileBlowup (S : Profile ι) (v : ι → ℝ) (η : ℝ) (i : ι × β) :
    dysonG (profileBlowup S β) (fun j => v j.1) η i = dysonG S v η i.1 := by
  rw [dysonG, profileBlowup_mul_lift]
  rfl

theorem dysonL_profileBlowup (S : Profile ι) (u : ι → ℝ) (η : ℝ) (i : ι × β) :
    dysonL (profileBlowup S β) (fun j => u j.1) η i = dysonL S u η i.1 := by
  rw [dysonL, profileBlowup_transpose_mul_lift]
  rfl

def PositiveDysonSolution.blowup {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (β : Type*) [Fintype β] [DecidableEq β] [Nonempty β] :
    PositiveDysonSolution (profileBlowup S β) (fun i => q i.1) η where
  u i := D.u i.1
  v i := D.v i.1
  u_pos i := D.u_pos i.1
  v_pos i := D.v_pos i.1
  u_eq i := by rw [dysonG_profileBlowup, dysonL_profileBlowup]; exact D.u_eq i.1
  v_eq i := by rw [dysonG_profileBlowup, dysonL_profileBlowup]; exact D.v_eq i.1

theorem PositiveDysonSolution.blowup_denominator {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) (i : ι × β) :
    (D.blowup β).denominator i = D.denominator i.1 := by
  change q i.1 + dysonG (profileBlowup S β) (fun j => D.v j.1) η i *
    dysonL (profileBlowup S β) (fun j => D.u j.1) η i = _
  rw [dysonG_profileBlowup, dysonL_profileBlowup]
  rfl

theorem PositiveDysonSolution.blowup_potential {S : Profile ι} {q : ι → ℝ} {η : ℝ}
    (D : PositiveDysonSolution S q η) :
    (D.blowup β).finitePotential = (Fintype.card β : ℝ) * D.finitePotential := by
  have he (p : ι × β) :
      Real.log ((D.blowup β).denominator p) - (D.blowup β).u p *
        (∑ j, profileBlowup S β p j * (D.blowup β).v j) =
      Real.log (D.denominator p.1) - D.u p.1 * (∑ j, S p.1 j * D.v j) := by
    rw [D.blowup_denominator]
    change Real.log (D.denominator p.1) - D.u p.1 *
      (∑ j : ι × β, profileBlowup S β p j * D.v j.1) = _
    rw [profileBlowup_mul_lift]
  unfold PositiveDysonSolution.finitePotential
  simp_rw [he]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem finiteDysonPotential_profileBlowup (S : Profile ι) (q : ι → ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (hq : ∀ i, 0 ≤ q i) {η : ℝ} (hη : 0 < η) :
    finiteDysonPotential (profileBlowup S β) (fun i => q i.1) (profileBlowup_nonneg hS)
      (fun i => hq i.1) hη = (Fintype.card β : ℝ) * finiteDysonPotential S q hS hq hη := by
  let D := canonicalPositiveDysonSolution S q hS hq hη
  rw [finiteDysonPotential_eq _ _ _ _ hη (D.blowup β), D.blowup_potential]
  rfl

end EllipticLaw.Section4
