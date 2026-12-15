module

public import EllipticLaw.Section5.SymmetricBrownPotentialPerturbation
public import EllipticLaw.PeriodicBandProfiles

/-! # Bounded envelopes on symmetric stochastic kernels -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weightedKernelProfile (K : Profile ι) (b : ι → ℝ) : Profile ι :=
  fun i j => b i * b j * K i j

def averageEnvelopeDifference (b c : ι → ℝ) : ℝ :=
  (∑ i, |b i - c i|) / Fintype.card ι

theorem weightedKernelProfile_nonneg (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) : ∀ i j, 0 ≤ weightedKernelProfile K b i j :=
  fun i j => mul_nonneg (mul_nonneg (hb i) (hb j)) (hK i j)

theorem weightedKernelProfile_symmetric (K : Profile ι) (hK : ∀ i j, K i j = K j i)
    (b : ι → ℝ) (i j : ι) : weightedKernelProfile K b i j = weightedKernelProfile K b j i := by
  unfold weightedKernelProfile
  rw [hK i j, mul_comm (b i) (b j)]

theorem weightedKernelProfile_row_bound (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    (hRows : ∀ i, (∑ j, K i j) = 1) (b : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hBound : ∀ i, b i ≤ B) (i : ι) :
    (∑ j, weightedKernelProfile K b i j) ≤ B ^ 2 := by
  calc
    _ ≤ ∑ j, B ^ 2 * K i j := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [hb i, hb j, hBound i, hBound j]) (hK i j))
    _ = B ^ 2 := by rw [← Finset.mul_sum, hRows i, mul_one]

theorem weightedKernelProfile_entry_cap (K : Profile ι) (hK : ∀ i j, 0 ≤ K i j)
    {ε B : ℝ} (hε : ∀ i j, K i j ≤ ε) (hB : 0 ≤ B)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hBound : ∀ i, b i ≤ B) (i j : ι) :
    weightedKernelProfile K b i j ≤ B ^ 2 * ε := by
  exact mul_le_mul (by nlinarith [hb i, hb j, hBound i, hBound j]) (hε i j)
    (hK i j) (sq_nonneg B)

theorem bounded_envelope_product_difference (b c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hbB : ∀ i, b i ≤ B) (hcB : ∀ i, c i ≤ B) (i j : ι) :
    |b i * b j - c i * c j| ≤ B * (|b i - c i| + |b j - c j|) := by
  have hEq : b i * b j - c i * c j = (b i - c i) * b j + c i * (b j - c j) := by ring
  rw [hEq]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (hb j), abs_of_nonneg (hc i)]
  have h1 := mul_le_mul_of_nonneg_left (hbB j) (abs_nonneg (b i - c i))
  have h2 := mul_le_mul_of_nonneg_right (hcB i) (abs_nonneg (b j - c j))
  nlinarith

theorem weightedKernelProfile_average_difference (K : Profile ι)
    (hK : ∀ i j, 0 ≤ K i j) (hRows : ∀ i, (∑ j, K i j) = 1)
    (hCols : ∀ j, (∑ i, K i j) = 1) (b c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hbB : ∀ i, b i ≤ B) (hcB : ∀ i, c i ≤ B) :
    averageProfileDifference (weightedKernelProfile K b) (weightedKernelProfile K c) ≤
      2 * B * averageEnvelopeDifference b c := by
  have hTerm (i j : ι) :
      |weightedKernelProfile K b i j - weightedKernelProfile K c i j| ≤
        B * (K i j * |b i - c i| + K i j * |b j - c j|) := by
    unfold weightedKernelProfile
    rw [← sub_mul, abs_mul, abs_of_nonneg (hK i j)]
    have h := mul_le_mul_of_nonneg_right
      (bounded_envelope_product_difference b c hB hb hc hbB hcB i j) (hK i j)
    nlinarith
  have hSum : (∑ i, ∑ j, |weightedKernelProfile K b i j - weightedKernelProfile K c i j|) ≤
      2 * B * ∑ i, |b i - c i| := by
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hTerm i j))).trans_eq
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ i, ∑ j, K i j * |b i - c i|) = ∑ i, |b i - c i| := by
      simp_rw [← Finset.sum_mul, hRows, one_mul]
    have h2 : (∑ i, ∑ j, K i j * |b j - c j|) = ∑ j, |b j - c j| := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hCols, one_mul]
    rw [h1, h2]
    ring
  unfold averageProfileDifference averageEnvelopeDifference
  have h := div_le_div_of_nonneg_right hSum (Nat.cast_nonneg (Fintype.card ι))
  convert h using 1 <;> ring

end EllipticLaw.Section5
