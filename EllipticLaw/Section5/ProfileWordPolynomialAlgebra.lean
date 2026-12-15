module

public import EllipticLaw.Section5.ProfileCStarMomentConvergence

/-! # Finite word polynomials multiply by concatenating words -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem profileCStarWord_append (S : Profile ι) (a : ι → ℂ)
    (W V : List ProfileStarLetter) :
    profileCStarWord S a (W ++ V) = profileCStarWord S a W * profileCStarWord S a V := by
  simp [profileCStarWord, List.map_append, List.prod_append]

theorem profileWordPolynomialEval_append (S : Profile ι) (a : ι → ℂ)
    (P Q : ProfileWordPolynomial) :
    profileWordPolynomialEval S a (P ++ Q) =
      profileWordPolynomialEval S a P + profileWordPolynomialEval S a Q := by
  simp [profileWordPolynomialEval, List.map_append, List.sum_append]

def profileWordPolynomialMul (P Q : ProfileWordPolynomial) : ProfileWordPolynomial :=
  P.flatMap (fun p => Q.map (fun q => (p.1 * q.1, p.2 ++ q.2)))

theorem profileWordPolynomialEval_left_term (S : Profile ι) (a : ι → ℂ)
    (p : ℂ × List ProfileStarLetter) (Q : ProfileWordPolynomial) :
    profileWordPolynomialEval S a (Q.map (fun q => (p.1 * q.1, p.2 ++ q.2))) =
      (p.1 • profileCStarWord S a p.2) * profileWordPolynomialEval S a Q := by
  induction Q with
  | nil => simp [profileWordPolynomialEval]
  | cons q Q ih =>
    change (p.1 * q.1) • profileCStarWord S a (p.2 ++ q.2) +
      profileWordPolynomialEval S a (Q.map (fun q => (p.1 * q.1, p.2 ++ q.2))) = _
    rw [ih, profileCStarWord_append]
    change _ = (p.1 • profileCStarWord S a p.2) *
      (q.1 • profileCStarWord S a q.2 + profileWordPolynomialEval S a Q)
    rw [mul_add, smul_mul_smul]

theorem profileWordPolynomialEval_mul (S : Profile ι) (a : ι → ℂ)
    (P Q : ProfileWordPolynomial) :
    profileWordPolynomialEval S a (profileWordPolynomialMul P Q) =
      profileWordPolynomialEval S a P * profileWordPolynomialEval S a Q := by
  induction P with
  | nil => simp [profileWordPolynomialMul, profileWordPolynomialEval]
  | cons p P ih =>
    change profileWordPolynomialEval S a
      ((Q.map (fun q => (p.1 * q.1, p.2 ++ q.2))) ++ profileWordPolynomialMul P Q) = _
    rw [profileWordPolynomialEval_append, profileWordPolynomialEval_left_term, ih]
    change _ = (p.1 • profileCStarWord S a p.2 + profileWordPolynomialEval S a P) *
      profileWordPolynomialEval S a Q
    rw [add_mul]

def profileWordPolynomialPow (P : ProfileWordPolynomial) : ℕ → ProfileWordPolynomial
  | 0 => [(1, [])]
  | k + 1 => profileWordPolynomialMul (profileWordPolynomialPow P k) P

theorem profileWordPolynomialEval_pow (S : Profile ι) (a : ι → ℂ)
    (P : ProfileWordPolynomial) (k : ℕ) :
    profileWordPolynomialEval S a (profileWordPolynomialPow P k) =
      profileWordPolynomialEval S a P ^ k := by
  induction k with
  | zero => simp [profileWordPolynomialPow, profileWordPolynomialEval, profileCStarWord]
  | succ k ih => rw [profileWordPolynomialPow, profileWordPolynomialEval_mul, ih, pow_succ]

end EllipticLaw.Section5
