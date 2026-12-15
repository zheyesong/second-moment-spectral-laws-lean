module

public import EllipticLaw.Section4.RandomRevealRecord
public import EllipticLaw.Section4.GibbsEnergy

/-! # Exact linear energy averages under the actual reveal posterior -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

theorem randomRevealAverage_add (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) (F G : FiniteLaw α → ℝ) :
    randomRevealAverage P bits m hm (fun Q => F Q + G Q) =
      randomRevealAverage P bits m hm F + randomRevealAverage P bits m hm G := by
  simp only [randomRevealAverage, mul_add, Finset.sum_add_distrib]

theorem randomRevealAverage_const (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) (c : ℝ) : randomRevealAverage P bits m hm (fun _ => c) = c := by
  change (∑ r, (randomRevealLaw P bits m hm).mass r * c) = c
  rw [← Finset.sum_mul, (randomRevealLaw P bits m hm).total, one_mul]

theorem randomRevealAverage_expect (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) (f : α → ℝ) :
    randomRevealAverage P bits m hm (fun Q => ∑ a, Q.mass a * f a) = ∑ a, P.mass a * f a := by
  unfold randomRevealAverage
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [← mul_assoc, ← Finset.sum_mul]
  change randomRevealAverage P bits m hm (fun Q => Q.mass a) * f a = _
  rw [randomRevealAverage_mass]

theorem randomRevealAverage_edge_energy [DecidableEq ι]
    (P : FiniteLaw (Equiv.Perm ι)) (bits : ι → Equiv.Perm ι → Bool)
    (m : ℕ) (hm : 0 < m) (E : Profile ι) :
    randomRevealAverage P bits m hm (fun Q => ∑ i, ∑ j, edgeMarginal Q i j * E i j) =
      ∑ i, ∑ j, edgeMarginal P i j * E i j := by
  have he (Q : FiniteLaw (Equiv.Perm ι)) := permutation_mean_edge_energy Q E
  simp_rw [← he]
  exact randomRevealAverage_expect P bits m hm (fun σ => ∑ i, E i (σ i))

end EllipticLaw.Section4
