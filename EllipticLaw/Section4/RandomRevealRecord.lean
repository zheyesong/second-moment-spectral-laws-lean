module

public import EllipticLaw.Section4.RevealEntropyBudget
public import EllipticLaw.Section4.RevealHistorySampling

/-! # The actual random-depth reveal record and (4.30) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

abbrev RandomRevealRecord (ι : Type*) (m : ℕ) := Σ k : Fin m, RevealHistory ι k.val

def randomRevealLaw (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m) :
    FiniteLaw (RandomRevealRecord ι m) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (FiniteLaw.uniform (Fin m)).sigma (fun k => revealHistoryLaw P bits k.val)

def randomRevealPosterior (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ)
    (r : RandomRevealRecord ι m) : FiniteLaw α :=
  revealHistoryPosterior P bits r.1.val r.2

theorem randomRevealLaw_mass (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m)
    (r : RandomRevealRecord ι m) :
    (randomRevealLaw P bits m hm).mass r =
      (m : ℝ)⁻¹ * (revealHistoryLaw P bits r.1.val).mass r.2 := by
  simp only [randomRevealLaw, FiniteLaw.sigma, FiniteLaw.uniform, Fintype.card_fin]

def randomRevealAverage (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m)
    (F : FiniteLaw α → ℝ) : ℝ :=
  ∑ r, (randomRevealLaw P bits m hm).mass r * F (randomRevealPosterior P bits m r)

theorem randomRevealAverage_nonneg (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m)
    (F : FiniteLaw α → ℝ) (hF : ∀ Q, 0 ≤ F Q) : 0 ≤ randomRevealAverage P bits m hm F :=
  Finset.sum_nonneg (fun r _ => mul_nonneg ((randomRevealLaw P bits m hm).nonneg r) (hF _))

theorem randomRevealAverage_mono (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m)
    (F G : FiniteLaw α → ℝ) (hFG : ∀ Q, F Q ≤ G Q) :
    randomRevealAverage P bits m hm F ≤ randomRevealAverage P bits m hm G :=
  Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hFG _) ((randomRevealLaw P bits m hm).nonneg r))

theorem randomRevealAverage_eq (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m)
    (F : FiniteLaw α → ℝ) :
    randomRevealAverage P bits m hm F =
      (∑ k ∈ Finset.range m, revealHistoryAverage P bits k F) / m := by
  simp only [randomRevealAverage, randomRevealLaw_mass, randomRevealPosterior,
    Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum]
  change (m : ℝ)⁻¹ * (∑ k : Fin m, revealHistoryAverage P bits k.val F) = _
  rw [← Finset.sum_range (n := m) (fun k => revealHistoryAverage P bits k F)]
  ring

theorem randomReveal_covariance_bound (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) :
    randomRevealAverage P bits m hm (fun Q => coordinateCovarianceSqSum Q bits) ≤
      (Fintype.card ι : ℝ) ^ 2 * Real.log 2 / (8 * m) := by
  rw [randomRevealAverage_eq]
  exact uniform_reveal_covariance_budget P bits hm

theorem randomRevealAverage_mass (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) (a : α) :
    randomRevealAverage P bits m hm (fun Q => Q.mass a) = P.mass a := by
  rw [randomRevealAverage_eq]
  simp_rw [revealHistoryAverage_mass]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hm))

def randomRevealJoint (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m) :
    FiniteLaw (RandomRevealRecord ι m × α) :=
  (randomRevealLaw P bits m hm).compProd (randomRevealPosterior P bits m)

theorem randomRevealJoint_original_marginal [DecidableEq α]
    (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m) :
    (randomRevealJoint P bits m hm).map Prod.snd = P := by
  rw [randomRevealJoint, FiniteLaw.compProd_map_snd]
  apply FiniteLaw.ext_mass
  funext a
  exact randomRevealAverage_mass P bits m hm a

theorem randomRevealJoint_record_marginal [DecidableEq ι]
    (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m) :
    (randomRevealJoint P bits m hm).map Prod.fst = randomRevealLaw P bits m hm :=
  FiniteLaw.compProd_map_fst _ _

theorem randomRevealJoint_actual_posterior [DecidableEq α] [DecidableEq ι]
    (P : FiniteLaw α) (bits : ι → α → Bool) (m : ℕ) (hm : 0 < m)
    (r : RandomRevealRecord ι m) (hr : 0 < (randomRevealLaw P bits m hm).mass r) :
    ((randomRevealJoint P bits m hm).condition Prod.fst r).map Prod.snd =
      randomRevealPosterior P bits m r :=
  FiniteLaw.compProd_condition_fst_map_snd _ _ r hr

theorem randomReveal_likelihood [DecidableEq ι] (P : FiniteLaw α) (bits : ι → α → Bool)
    (m : ℕ) (hm : 0 < m) (r : RandomRevealRecord ι m) (a : α) :
    (randomRevealLaw P bits m hm).mass r * (randomRevealPosterior P bits m r).mass a =
      if revealHistoryConsistent bits a r.1.val r.2 then
        (m : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹ ^ r.1.val * P.mass a else 0 := by
  rw [randomRevealLaw_mass, randomRevealPosterior, mul_assoc, revealHistory_likelihood]
  by_cases h : revealHistoryConsistent bits a r.1.val r.2 <;> simp only [h, if_true, if_false, mul_zero]
  ring

end EllipticLaw.Section4
