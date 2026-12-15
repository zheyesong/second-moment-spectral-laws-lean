module

public import EllipticLaw.Model
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Symmetric circulant variance profiles

Uniform weights on a nonempty symmetric set of steps give a symmetric stochastic
profile. This includes periodic band profiles and imposes no irreducibility
condition on the step set.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def circulantProfile {ι : Type*} [AddCommGroup ι] (w : ι → ℝ) : Profile ι :=
  fun i j => w (j-i)

theorem circulantProfile_stochastic {ι : Type*} [Fintype ι] [AddCommGroup ι]
    (w : ι → ℝ) (h0 : ∀ x, 0 ≤ w x) (hsym : ∀ x, w (-x)=w x) (hSum : ∑ x, w x=1) :
    SymmetricStochastic (circulantProfile w) := by
  constructor
  · intro i j
    exact h0 (j-i)
  · intro i j
    change w (j-i)=w (i-j)
    rw [← neg_sub i j,hsym]
  · intro i
    exact ((Equiv.subRight i).sum_comp w).trans hSum

def uniformStepKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) : ι → ℝ :=
  fun x => if x∈A then 1/(A.card:ℝ) else 0

theorem uniformStepKernel_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι) :
    0 ≤ uniformStepKernel A x := by
  unfold uniformStepKernel
  split_ifs <;> positivity

theorem uniformStepKernel_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (x : ι) :
    uniformStepKernel A x ≤ 1/(A.card:ℝ) := by
  unfold uniformStepKernel
  split_ifs
  · exact le_rfl
  · positivity

theorem uniformStepKernel_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (hA : A.Nonempty) :
    ∑ x, uniformStepKernel A x=1 := by
  have hc : (A.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hA
  simp [uniformStepKernel,Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.inter_univ,
    Finset.univ_inter,nsmul_eq_mul,hc]

theorem uniformStepKernel_neg {ι : Type*} [Fintype ι] [AddCommGroup ι] [DecidableEq ι]
    (A : Finset ι) (hA : ∀ x, (-x∈A ↔ x∈A)) (x : ι) :
    uniformStepKernel A (-x)=uniformStepKernel A x := by
  simp only [uniformStepKernel,hA x]

def symmetricStepProfileSequence (A : (n : ℕ) → Finset (Fin (n+1)))
    (hA : ∀ n, (A n).Nonempty) (hneg : ∀ n x, (-x∈A n ↔ x∈A n))
    (ε : ℕ → ℝ) (hBound : ∀ n, 1/((A n).card:ℝ) ≤ ε n)
    (hε : Tendsto ε atTop (nhds 0)) : ProfileSequence where
  S n := circulantProfile (uniformStepKernel (A n))
  stochastic n := circulantProfile_stochastic _ (uniformStepKernel_nonneg (A n))
    (uniformStepKernel_neg (A n) (hneg n)) (uniformStepKernel_sum (A n) (hA n))
  epsilon := ε
  entry_le n i j := (uniformStepKernel_le (A n) (j-i)).trans (hBound n)
  vanishing := hε

end EllipticLaw
