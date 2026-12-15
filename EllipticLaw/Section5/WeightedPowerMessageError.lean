module

public import EllipticLaw.Section5.KernelOscillationPerturbation

/-! # One tree attachment is controlled by mean envelope oscillation -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι]

theorem weighted_power_step_identity (K : Profile ι) (hRows : ∀ i, (∑ j, K i j) = 1)
    (b : ι → ℝ) (p q : ℕ) (i : ι) :
    (∑ j, weightedKernelProfile K b i j * b j ^ (2 * p)) * b i ^ (2 * q) -
      b i ^ (2 * (p + q + 1)) =
      b i ^ (2 * q + 1) * ∑ j, K i j * (b j ^ (2 * p + 1) - b i ^ (2 * p + 1)) := by
  have hSum : (∑ j, weightedKernelProfile K b i j * b j ^ (2 * p)) =
      b i * ∑ j, K i j * b j ^ (2 * p + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [weightedKernelProfile, pow_succ]
    ring
  rw [hSum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hRows i, one_mul]
  simp only [mul_add, mul_one, pow_add, pow_one]
  ring

theorem weighted_power_step_error (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (hRows : ∀ i, (∑ j, K i j) = 1) (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B) (p q : ℕ) (i : ι) :
    |(∑ j, weightedKernelProfile K b i j * b j ^ (2 * p)) * b i ^ (2 * q) -
      b i ^ (2 * (p + q + 1))| ≤
      (B ^ (2 * q + 1) * ((2 * p + 1 : ℕ) : ℝ) * B ^ (2 * p)) * kernelEnvelopeOscillation K b i := by
  rw [weighted_power_step_identity K hRows, abs_mul, abs_of_nonneg (pow_nonneg (hb i) _)]
  have hSum : |∑ j, K i j * (b j ^ (2 * p + 1) - b i ^ (2 * p + 1))| ≤
      (∑ j, K i j * |b j ^ (2 * p + 1) - b i ^ (2 * p + 1)|) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    simp only [abs_mul, abs_of_nonneg (hK i _)]
  have hOsc := kernel_power_oscillation_bound K hK b hB hb hbB (2 * p + 1) i
  simp only [Nat.add_sub_cancel] at hOsc
  have hPow := pow_le_pow_left₀ (hb i) (hbB i) (2 * q + 1)
  have h := mul_le_mul hPow (hSum.trans hOsc) (abs_nonneg _)
    (pow_nonneg hB (2 * q + 1))
  exact h.trans_eq (by ring)

theorem weighted_power_step_average_error (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (hRows : ∀ i, (∑ j, K i j) = 1) (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i, b i ≤ B) (p q : ℕ) :
    ((∑ i, |(∑ j, weightedKernelProfile K b i j * b j ^ (2 * p)) * b i ^ (2 * q) -
      b i ^ (2 * (p + q + 1))|) / (Fintype.card ι : ℝ)) ≤
      (B ^ (2 * q + 1) * ((2 * p + 1 : ℕ) : ℝ) * B ^ (2 * p)) * averageKernelOscillation K b := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    weighted_power_step_error K hK hRows b hB hb hbB p q i)
  rw [← Finset.mul_sum] at h
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by
    unfold averageKernelOscillation; ring)

end EllipticLaw.Section5
