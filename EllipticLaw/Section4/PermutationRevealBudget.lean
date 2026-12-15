module

public import EllipticLaw.Section4.RevealInformationCost
public import EllipticLaw.Section4.PermutationMarginals

/-! # Equations (4.29)–(4.30) for actual permutation activity reveals -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permutationActivityBit (i : ι) (σ : Equiv.Perm ι) : Bool := decide (σ i ≠ i)

theorem permutationActivityBit_probability (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    (P.map (permutationActivityBit i)).mass true = activityProbability P i := by
  have ht (σ : Equiv.Perm ι) :
      (if permutationActivityBit i σ = true then P.mass σ else 0) =
        P.mass σ - (if σ i = i then P.mass σ else 0) := by
    by_cases h : σ i = i <;> simp [permutationActivityBit, h]
  rw [FiniteLaw.map_mass]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, P.total]
  rfl

def activityCovariance (P : FiniteLaw (Equiv.Perm ι)) : Profile ι :=
  fun i j => P.binaryCovariance (permutationActivityBit i) (permutationActivityBit j)

def profileFrobeniusSq (A : Profile ι) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

theorem profileFrobeniusSq_nonneg (A : Profile ι) : 0 ≤ profileFrobeniusSq A :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem activityCovariance_symmetric (P : FiniteLaw (Equiv.Perm ι)) (i j : ι) :
    activityCovariance P i j = activityCovariance P j i :=
  P.binaryCovariance_comm _ _

theorem activityCovariance_diagonal (P : FiniteLaw (Equiv.Perm ι)) (i : ι) :
    activityCovariance P i i = activityProbability P i * (1 - activityProbability P i) := by
  have he : (P.map (fun σ => (permutationActivityBit i σ, permutationActivityBit i σ))).mass (true, true) =
      (P.map (permutationActivityBit i)).mass true := by
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : permutationActivityBit i σ = true <;> simp [h]
  change (P.map (fun σ => (permutationActivityBit i σ, permutationActivityBit i σ))).mass (true, true) -
    (P.map (permutationActivityBit i)).mass true * (P.map (permutationActivityBit i)).mass true = _
  rw [he, permutationActivityBit_probability]
  ring

theorem permutation_reveal_information_cost [Nonempty ι] (P : FiniteLaw (Equiv.Perm ι))
    (m : ℕ) (hm : 0 < m) :
    P.entropy - randomRevealAverage P permutationActivityBit m hm (fun Q => Q.entropy) ≤ m * Real.log 2 :=
  randomReveal_information_cost P permutationActivityBit m hm

theorem permutation_reveal_covariance_bound [Nonempty ι] (P : FiniteLaw (Equiv.Perm ι))
    (m : ℕ) (hm : 0 < m) :
    randomRevealAverage P permutationActivityBit m hm (fun Q => profileFrobeniusSq (activityCovariance Q)) ≤
      (Fintype.card ι : ℝ) ^ 2 * Real.log 2 / (8 * m) :=
  randomReveal_covariance_bound P permutationActivityBit m hm

end EllipticLaw.Section4
