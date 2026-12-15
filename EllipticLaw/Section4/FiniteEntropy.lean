module

public import EllipticLaw.Section4.PermanentBounds

/-! # Finite Shannon entropy and the exact Gibbs identity (4.28) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1


variable {α : Type*} [Fintype α]

def FiniteLaw.entropy (P : FiniteLaw α) : ℝ := - ∑ a, P.mass a * Real.log (P.mass a)

theorem FiniteLaw.mass_le_one (P : FiniteLaw α) (a : α) : P.mass a ≤ 1 := by
  simpa only [P.total] using Finset.single_le_sum (s := Finset.univ)
    (fun i _ => P.nonneg i) (Finset.mem_univ a)

theorem FiniteLaw.entropy_nonneg (P : FiniteLaw α) : 0 ≤ P.entropy := by
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro a _
  exact mul_nonpos_of_nonneg_of_nonpos (P.nonneg a)
    (Real.log_nonpos (P.nonneg a) (P.mass_le_one a))


def weightTotal {α : Type*} [Fintype α] (W : α → ℝ) : ℝ := ∑ a, W a

def normalizedWeightLaw {α : Type*} [Fintype α] (W : α → ℝ)
    (hW : ∀ a, 0 ≤ W a) (hZ : 0 < weightTotal W) : FiniteLaw α where
  mass := fun a => W a / weightTotal W
  nonneg := fun a => div_nonneg (hW a) hZ.le
  total := by rw [← Finset.sum_div]; exact div_self hZ.ne'

theorem gibbs_weight_entropy_identity {α : Type*} [Fintype α] (W : α → ℝ)
    (hW : ∀ a, 0 ≤ W a) (hZ : 0 < weightTotal W) :
    (∑ a, (normalizedWeightLaw W hW hZ).mass a * Real.log (W a)) +
      (normalizedWeightLaw W hW hZ).entropy = Real.log (weightTotal W) := by
  let P := normalizedWeightLaw W hW hZ
  have hterm (a : α) : P.mass a * Real.log (W a) - P.mass a * Real.log (P.mass a) =
      P.mass a * Real.log (weightTotal W) := by
    by_cases hw : W a = 0
    · simp [P, normalizedWeightLaw, hw]
    · have hp : P.mass a = W a / weightTotal W := rfl
      rw [hp, Real.log_div hw hZ.ne']
      ring
  change (∑ a, P.mass a * Real.log (W a)) - (∑ a, P.mass a * Real.log (P.mass a)) = _
  rw [← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [← Finset.sum_mul, P.total, one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permutationWeight (A : Profile ι) (σ : Equiv.Perm ι) : ℝ := ∏ i, A i (σ i)

theorem permutationWeight_nonneg (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (σ : Equiv.Perm ι) :
    0 ≤ permutationWeight A σ := Finset.prod_nonneg (fun i _ => hA i (σ i))

theorem permutationWeight_total (A : Profile ι) : weightTotal (permutationWeight A) = Matrix.permanent A := by
  simpa only [weightTotal, permutationWeight, Matrix.permanent, Matrix.transpose_apply] using!
    Matrix.permanent_transpose A

def permutationGibbsLaw (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j) (hZ : 0 < Matrix.permanent A) :
    FiniteLaw (Equiv.Perm ι) :=
  normalizedWeightLaw (permutationWeight A) (permutationWeight_nonneg A hA)
    (by rwa [permutationWeight_total])

theorem permutationGibbsLaw_mass (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) (σ : Equiv.Perm ι) :
    (permutationGibbsLaw A hA hZ).mass σ = permutationWeight A σ / Matrix.permanent A := by
  simp only [permutationGibbsLaw, normalizedWeightLaw, permutationWeight_total]

theorem log_permanent_eq_mean_logWeight_add_entropy (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hZ : 0 < Matrix.permanent A) :
    Real.log (Matrix.permanent A) =
      (∑ σ, (permutationGibbsLaw A hA hZ).mass σ * Real.log (permutationWeight A σ)) +
        (permutationGibbsLaw A hA hZ).entropy := by
  have hh := gibbs_weight_entropy_identity (permutationWeight A) (permutationWeight_nonneg A hA)
    (by rwa [permutationWeight_total])
  simpa only [permutationGibbsLaw, permutationWeight_total] using! hh.symm

end EllipticLaw.Section4
