module

public import EllipticLaw.Section4.FiniteLawKernels
public import EllipticLaw.Section4.BinaryCovarianceInformation

/-! # A uniformly selected coordinate and its actual revealed indicator -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι]

def FiniteLaw.uniform (ι : Type*) [Fintype ι] [Nonempty ι] : FiniteLaw ι where
  mass := fun _ => (Fintype.card ι : ℝ)⁻¹
  nonneg := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def revealStepLaw [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool) : FiniteLaw (ι × Bool) :=
  (FiniteLaw.uniform ι).compProd (fun i => P.map (bits i))

def revealStepAverage [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (F : FiniteLaw α → ℝ) : ℝ :=
  ∑ ib, (revealStepLaw P bits).mass ib * F (P.condition (bits ib.1) ib.2)

theorem revealStepAverage_eq [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (F : FiniteLaw α → ℝ) :
    revealStepAverage P bits F = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, ∑ b, (P.map (bits i)).mass b * F (P.condition (bits i) b) := by
  simp only [revealStepAverage, revealStepLaw, FiniteLaw.compProd, FiniteLaw.uniform,
    Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]

theorem revealStepAverage_const [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool) (c : ℝ) :
    revealStepAverage P bits (fun _ => c) = c := by
  unfold revealStepAverage
  rw [← Finset.sum_mul, (revealStepLaw P bits).total, one_mul]

theorem revealStepAverage_nonneg [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (F : FiniteLaw α → ℝ) (hF : ∀ Q, 0 ≤ F Q) : 0 ≤ revealStepAverage P bits F :=
  Finset.sum_nonneg (fun ib _ => mul_nonneg ((revealStepLaw P bits).nonneg ib) (hF _))

theorem revealStepAverage_mono [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (F G : FiniteLaw α → ℝ) (hFG : ∀ Q, F Q ≤ G Q) :
    revealStepAverage P bits F ≤ revealStepAverage P bits G :=
  Finset.sum_le_sum (fun ib _ => mul_le_mul_of_nonneg_left (hFG _) ((revealStepLaw P bits).nonneg ib))

theorem revealStepAverage_sub [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (F G : FiniteLaw α → ℝ) :
    revealStepAverage P bits (fun Q => F Q - G Q) =
      revealStepAverage P bits F - revealStepAverage P bits G := by
  simp only [revealStepAverage, mul_sub, Finset.sum_sub_distrib]

theorem revealStepAverage_mul [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (F : FiniteLaw α → ℝ) (c : ℝ) :
    revealStepAverage P bits (fun Q => c * F Q) = c * revealStepAverage P bits F := by
  simp only [revealStepAverage, Finset.mul_sum, mul_left_comm]

def coordinateEntropySum (P : FiniteLaw α) (bits : ι → α → Bool) : ℝ :=
  ∑ i, (P.map (bits i)).entropy

def coordinateInformationSum (P : FiniteLaw α) (bits : ι → α → Bool) : ℝ :=
  ∑ i, ∑ j, P.mutualInformation (bits i) (bits j)

def coordinateCovarianceSqSum (P : FiniteLaw α) (bits : ι → α → Bool) : ℝ :=
  ∑ i, ∑ j, (P.binaryCovariance (bits i) (bits j)) ^ 2

theorem coordinateEntropySum_nonneg (P : FiniteLaw α) (bits : ι → α → Bool) :
    0 ≤ coordinateEntropySum P bits := Finset.sum_nonneg (fun i _ => (P.map (bits i)).entropy_nonneg)

theorem coordinateEntropySum_le (P : FiniteLaw α) (bits : ι → α → Bool) :
    coordinateEntropySum P bits ≤ Fintype.card ι * Real.log 2 := by
  calc
    _ ≤ ∑ _i : ι, Real.log 2 := Finset.sum_le_sum (fun i _ => (P.map (bits i)).entropy_bool_le)
    _ = _ := by simp

theorem coordinateInformationSum_nonneg (P : FiniteLaw α) (bits : ι → α → Bool) :
    0 ≤ coordinateInformationSum P bits :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => P.mutualInformation_nonneg _ _))

theorem coordinateCovarianceSqSum_bound (P : FiniteLaw α) (bits : ι → α → Bool) :
    8 * coordinateCovarianceSqSum P bits ≤ coordinateInformationSum P bits := by
  simp only [coordinateCovarianceSqSum, coordinateInformationSum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    P.binary_information_covariance_bound (bits i) (bits j)))

theorem revealStep_entropy_drop [Nonempty ι] (P : FiniteLaw α) (bits : ι → α → Bool) :
    coordinateEntropySum P bits - revealStepAverage P bits (fun Q => coordinateEntropySum Q bits) =
      (Fintype.card ι : ℝ)⁻¹ * coordinateInformationSum P bits := by
  have hcol (j : ι) :
      (∑ b, (P.map (bits j)).mass b * coordinateEntropySum (P.condition (bits j) b) bits) =
        ∑ i, P.conditionalVariableEntropy (bits i) (bits j) := by
    simp only [coordinateEntropySum, FiniteLaw.conditionalVariableEntropy, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [revealStepAverage_eq]
  simp_rw [hcol]
  have hconst : coordinateEntropySum P bits = (Fintype.card ι : ℝ)⁻¹ *
      ∑ _j : ι, coordinateEntropySum P bits := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  conv_lhs => lhs; rw [hconst]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [coordinateInformationSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coordinateEntropySum, ← Finset.sum_sub_distrib,
    FiniteLaw.mutualInformation_eq_entropy_sub_conditional]

end EllipticLaw.Section4
