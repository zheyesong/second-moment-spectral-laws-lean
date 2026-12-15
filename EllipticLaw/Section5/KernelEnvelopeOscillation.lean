module

public import EllipticLaw.Section5.WeightedKernelProfiles
public import Mathlib.Algebra.Order.Ring.Abs

/-! # Kernel-averaged oscillation and its polynomial control -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι]

def kernelEnvelopeOscillation (K : Profile ι) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, K i j * |b j - b i|

def averageKernelOscillation (K : Profile ι) (b : ι → ℝ) : ℝ :=
  (∑ i, kernelEnvelopeOscillation K b i) / Fintype.card ι

theorem kernelEnvelopeOscillation_nonneg (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (b : ι → ℝ) (i : ι) : 0 ≤ kernelEnvelopeOscillation K b i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hK i j) (abs_nonneg _))

theorem averageKernelOscillation_nonneg (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j) (b : ι → ℝ) :
    0 ≤ averageKernelOscillation K b :=
  div_nonneg (Finset.sum_nonneg (fun i _ => kernelEnvelopeOscillation_nonneg K hK b i)) (Nat.cast_nonneg _)

theorem bounded_power_difference (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B) (k : ℕ) (i j : ι) :
    |b j ^ k - b i ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |b j - b i| := by
  have h := abs_pow_sub_pow_le (b j) (b i) k
  rw [abs_of_nonneg (hb j), abs_of_nonneg (hb i)] at h
  have hp : max (b j) (b i) ^ (k - 1) ≤ B ^ (k - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (hb j)) (max_le (hbB j) (hbB i)) _
  have hMul := mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg (b j - b i)) (Nat.cast_nonneg k))
  nlinarith

theorem kernel_power_oscillation_bound (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B)
    (k : ℕ) (i : ι) :
    (∑ j, K i j * |b j ^ k - b i ^ k|) ≤
      ((k : ℝ) * B ^ (k - 1)) * kernelEnvelopeOscillation K b i := by
  calc
    _ ≤ ∑ j, K i j * ((k : ℝ) * B ^ (k - 1) * |b j - b i|) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (bounded_power_difference b hB hb hbB k i j) (hK i j))
    _ = _ := by simp only [kernelEnvelopeOscillation, Finset.mul_sum]; congr 1; funext j; ring

theorem average_kernel_power_oscillation_bound (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B)
    (k : ℕ) :
    ((∑ i, ∑ j, K i j * |b j ^ k - b i ^ k|) / (Fintype.card ι : ℝ)) ≤
      ((k : ℝ) * B ^ (k - 1)) * averageKernelOscillation K b := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    kernel_power_oscillation_bound K hK b hB hb hbB k i)
  rw [← Finset.mul_sum] at h
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by
    unfold averageKernelOscillation; ring)

end EllipticLaw.Section5
