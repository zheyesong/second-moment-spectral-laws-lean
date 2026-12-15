module

public import EllipticLaw.Section5.WeightedKernelProfiles
public import EllipticLaw.Section5.PeriodicBandStepCounts

/-! # The literal weighted periodic bands and all finite variance bounds -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Fin.NatCast
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def periodicBandKernel (n W : ℕ) : Profile (Fin (n + 1)) :=
  fun i j => if j - i ∈ periodicBandSupport n (W + 1) then 1 / (2 * W + 1 : ℝ) else 0

def sampledEnvelope (b : ℝ → ℝ) (n : ℕ) (i : Fin (n + 1)) : ℝ := b (i.val / (n + 1 : ℝ))

def weightedPeriodicBandProfile (b : ℝ → ℝ) (n W : ℕ) : Profile (Fin (n + 1)) :=
  weightedKernelProfile (periodicBandKernel n W) (sampledEnvelope b n)

theorem periodicBandKernel_nonneg (n W : ℕ) : ∀ i j, 0 ≤ periodicBandKernel n W i j := by
  intro i j
  unfold periodicBandKernel
  split_ifs <;> positivity

theorem periodicBandKernel_symmetric (n W : ℕ) (i j : Fin (n + 1)) :
    periodicBandKernel n W i j = periodicBandKernel n W j i := by
  unfold periodicBandKernel
  have h := periodicBandSupport_neg n (W + 1) (i - j)
  rw [neg_sub] at h
  simp only [h]

theorem periodicBandKernel_row_sum (n W : ℕ) (i : Fin (n + 1)) :
    (∑ j, periodicBandKernel n W i j) = (periodicBandSupport n (W + 1)).card / (2 * W + 1 : ℝ) := by
  have h := (Equiv.subRight i).sum_comp
    (fun x : Fin (n + 1) => if x ∈ periodicBandSupport n (W + 1) then 1 / (2 * W + 1 : ℝ) else 0)
  change (∑ j, periodicBandKernel n W i j) =
    ∑ x : Fin (n + 1), if x ∈ periodicBandSupport n (W + 1) then 1 / (2 * W + 1 : ℝ) else 0 at h
  rw [h]
  simp [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, div_eq_mul_inv]

theorem periodicBandKernel_row_le_one (n W : ℕ) (i : Fin (n + 1)) :
    (∑ j, periodicBandKernel n W i j) ≤ 1 := by
  rw [periodicBandKernel_row_sum]
  apply (div_le_one (by positivity : (0 : ℝ) < 2 * W + 1)).mpr
  exact_mod_cast periodicBandSupport_card_sharp_upper n W

theorem periodicBandKernel_stochastic_rows (n W : ℕ) (hW : 2 * W < n + 1) (i : Fin (n + 1)) :
    (∑ j, periodicBandKernel n W i j) = 1 := by
  rw [periodicBandKernel_row_sum, periodicBandSupport_card_exact n W hW]
  push_cast
  exact div_self (by positivity : (2 * W + 1 : ℝ) ≠ 0)

theorem periodicBandSupport_distance_all (n W : ℕ) (x : Fin (n + 1)) :
    x ∈ periodicBandSupport n (W + 1) ↔ cyclicStepDistance n x ≤ W := by
  by_cases hW : W < n + 1
  · exact periodicBandSupport_eq_distance n W hW x
  · have hx : x ∈ periodicBandSupport n (W + 1) := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr (by omega), by simp⟩)
    have hd : cyclicStepDistance n x ≤ W := (min_le_left _ _).trans (by have := x.isLt; omega)
    exact iff_of_true hx hd

theorem weightedPeriodicBandProfile_formula (b : ℝ → ℝ) (n W : ℕ) (i j : Fin (n + 1)) :
    weightedPeriodicBandProfile b n W i j =
      if cyclicStepDistance n (j - i) ≤ W then
        b (i.val / (n + 1 : ℝ)) * b (j.val / (n + 1 : ℝ)) / (2 * W + 1 : ℝ) else 0 := by
  simp only [weightedPeriodicBandProfile, weightedKernelProfile, sampledEnvelope, periodicBandKernel,
    periodicBandSupport_distance_all]
  split_ifs <;> simp [div_eq_mul_inv]

theorem weightedPeriodicBandProfile_nonneg (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x) (n W : ℕ) :
    ∀ i j, 0 ≤ weightedPeriodicBandProfile b n W i j :=
  weightedKernelProfile_nonneg _ (periodicBandKernel_nonneg n W) _ (fun i => hb _)

theorem weightedPeriodicBandProfile_symmetric (b : ℝ → ℝ) (n W : ℕ) (i j : Fin (n + 1)) :
    weightedPeriodicBandProfile b n W i j = weightedPeriodicBandProfile b n W j i :=
  weightedKernelProfile_symmetric _ (periodicBandKernel_symmetric n W) _ i j

theorem weightedPeriodicBandProfile_row_bound (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (n W : ℕ) (i : Fin (n + 1)) :
    (∑ j, weightedPeriodicBandProfile b n W i j) ≤ B ^ 2 := by
  calc
    _ ≤ ∑ j, B ^ 2 * periodicBandKernel n W i j := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (by
        dsimp [sampledEnvelope]
        nlinarith [hb (i.val / (n + 1 : ℝ)), hb (j.val / (n + 1 : ℝ)),
          hbB (i.val / (n + 1 : ℝ)), hbB (j.val / (n + 1 : ℝ))])
        (periodicBandKernel_nonneg n W i j))
    _ = B ^ 2 * ∑ j, periodicBandKernel n W i j := (Finset.mul_sum _ _ _).symm
    _ ≤ B ^ 2 * 1 := mul_le_mul_of_nonneg_left (periodicBandKernel_row_le_one n W i) (sq_nonneg B)
    _ = B ^ 2 := mul_one _

theorem weightedPeriodicBandProfile_entry_cap (b : ℝ → ℝ) (hb : ∀ x, 0 ≤ b x)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, b x ≤ B) (n W : ℕ) (i j : Fin (n + 1)) :
    weightedPeriodicBandProfile b n W i j ≤ B ^ 2 * (1 / (2 * W + 1 : ℝ)) := by
  apply weightedKernelProfile_entry_cap _ (periodicBandKernel_nonneg n W) _ hB _
    (fun i => hb _) (fun i => hbB _)
  intro k l
  unfold periodicBandKernel
  split_ifs
  · exact le_rfl
  · positivity

end EllipticLaw.Section5
