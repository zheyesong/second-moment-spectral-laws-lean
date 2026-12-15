module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NoncommRing

/-! # An exact finite-branch Schur-complement identity

The hypotheses are algebraic branch compression and an actual two-sided inverse.
No Dyson equation or probabilistic identity is assumed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option maxHeartbeats 800000

variable {A κ : Type*} [Ring A] [Fintype κ] [DecidableEq κ]

def branchResolventSum (r l : κ → A) (R : A) : A := ∑ a, r a * R * l a

theorem branchResolventSum_mul_root (r l : κ → A) (P R : A)
    (hlP : ∀ a, l a * P = 0) : branchResolventSum r l R * P = 0 := by
  unfold branchResolventSum
  rw [Finset.sum_mul]
  simp only [mul_assoc, hlP, mul_zero, Finset.sum_const_zero]

theorem branchResolventSum_mul_branch (r l : κ → A) (H R : A)
    (hRH : R * H = 1)
    (hCavity : ∀ a b, l a * H * r b = if a = b then H else 0) (b : κ) :
    branchResolventSum r l R * H * r b = r b := by
  unfold branchResolventSum
  rw [Finset.sum_mul, Finset.sum_mul]
  have hTerm (a : κ) : (r a * R * l a) * H * r b = if a = b then r b * R * H else 0 := by
    calc
      _ = r a * R * (l a * H * r b) := by noncomm_ring
      _ = _ := by rw [hCavity]; by_cases hab : a = b <;> simp [hab]
  simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_assoc, hRH, mul_one]

theorem branchResolventSum_cavity_inverse (r l : κ → A) (P H R : A)
    (hRH : R * H = 1) (hResolution : (∑ a, r a * l a) = 1 - P)
    (hCavity : ∀ a b, l a * H * r b = if a = b then H else 0) :
    branchResolventSum r l R * H * (1 - P) = 1 - P := by
  calc
    _ = (branchResolventSum r l R * H) * (∑ a, r a * l a) := by rw [hResolution]
    _ = ∑ b, (branchResolventSum r l R * H * r b) * l b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      noncomm_ring
    _ = ∑ b, r b * l b := by simp only [branchResolventSum_mul_branch r l H R hRH hCavity]
    _ = _ := hResolution

/-- An algebraic root Schur identity for a reduced inverse. -/
theorem root_schur_complement_mul_inverse (P H R C : A)
    (hP : P * P = P) (hHR : H * R = 1) (hCP : C * P = 0)
    (hC : C * H * (1 - P) = 1 - P) :
    (P * H * P - P * H * C * H * P) * (P * R * P) = P := by
  have hRoot : P * H * R * P = P := by rw [mul_assoc P H R, hHR, mul_one, hP]
  have hCroot : C * H * R * P = 0 := by rw [mul_assoc C H R, hHR, mul_one, hCP]
  have hSplit : (C * H * (1 - P)) * R * P = C * H * R * P - C * H * P * R * P := by noncomm_ring
  rw [hC, hCroot] at hSplit
  have hTail : C * H * P * R * P = -((1 - P) * R * P) := by
    rw [zero_sub] at hSplit
    exact neg_eq_iff_eq_neg.mp hSplit.symm
  calc
    _ = P * H * (P * P) * R * P - P * H * C * H * (P * P) * R * P := by noncomm_ring
    _ = P * H * P * R * P - P * H * C * H * P * R * P := by rw [hP]
    _ = P * H * P * R * P - P * H * (C * H * P * R * P) := by noncomm_ring
    _ = P * H * P * R * P - P * H * (-((1 - P) * R * P)) := by rw [hTail]
    _ = P * H * R * P := by noncomm_ring
    _ = P := hRoot

/-- The Schur identity for an explicit finite family of identical cavities. -/
theorem finite_branch_schur_complement (r l : κ → A) (P H R : A)
    (hP : P * P = P) (hHR : H * R = 1) (hRH : R * H = 1)
    (hlP : ∀ a, l a * P = 0) (hResolution : (∑ a, r a * l a) = 1 - P)
    (hCavity : ∀ a b, l a * H * r b = if a = b then H else 0) :
    (P * H * P - P * H * branchResolventSum r l R * H * P) * (P * R * P) = P :=
  root_schur_complement_mul_inverse P H R (branchResolventSum r l R) hP hHR
    (branchResolventSum_mul_root r l P R hlP)
    (branchResolventSum_cavity_inverse r l P H R hRH hResolution hCavity)

end EllipticLaw.Section4
