module

public import EllipticLaw.Section5.KernelEnvelopeOscillation

/-! # Mean envelope approximation controls mean stochastic-kernel oscillation -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι]

theorem abs_difference_two_point_bound (b c : ι → ℝ) (i j : ι) :
    |b j - b i| ≤ |c j - c i| + |b j - c j| + |b i - c i| := by
  have h1 := abs_sub_le (b j) (c j) (b i)
  have h2 := abs_sub_le (c j) (c i) (b i)
  rw [abs_sub_comm (c i) (b i)] at h2
  linarith

theorem averageKernelOscillation_envelope_perturbation (K : Profile ι)
    (hK : ∀ i j, 0 ≤ K i j) (hRows : ∀ i, (∑ j, K i j) = 1)
    (hCols : ∀ j, (∑ i, K i j) = 1) (b c : ι → ℝ) :
    averageKernelOscillation K b ≤ averageKernelOscillation K c + 2 * averageEnvelopeDifference b c := by
  have h1 : (∑ i, ∑ j, K i j * |b j - c j|) = ∑ j, |b j - c j| := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hCols, one_mul]
  have h2 : (∑ i, ∑ j, K i j * |b i - c i|) = ∑ i, |b i - c i| := by
    simp_rw [← Finset.sum_mul, hRows, one_mul]
  have hPoint (i j : ι) : K i j * |b j - b i| ≤
      K i j * |c j - c i| + K i j * |b j - c j| + K i j * |b i - c i| := by
    have h := mul_le_mul_of_nonneg_left (abs_difference_two_point_bound b c i j) (hK i j)
    simpa only [mul_add] using h
  have hTotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hPoint i j))
  simp only [Finset.sum_add_distrib] at hTotal
  rw [h1, h2] at hTotal
  have h := div_le_div_of_nonneg_right hTotal (Nat.cast_nonneg (Fintype.card ι))
  unfold averageKernelOscillation kernelEnvelopeOscillation averageEnvelopeDifference
  convert h using 1 <;> ring

end EllipticLaw.Section5
