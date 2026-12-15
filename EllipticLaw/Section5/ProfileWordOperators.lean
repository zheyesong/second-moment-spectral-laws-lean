module

public import EllipticLaw.Section5.ProfileWordCovariance
public import EllipticLaw.Section5.ProfileWordTreeRecursion

/-! # Concrete Fock operators for diagonal/circular profile star words -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def profileStarWordOperator (S : Profile ι) (a : ι → ℂ) : ProfileStarLetter →
    FockOperatorMatrix ι ((ι × ι) × Bool)
  | .diagonal b => scalarMatrixTensor (Matrix.diagonal (fun i => if b then star (a i) else a i)) 1
  | .circular b => ∑ e : ι × ι, scalarMatrixTensor (circularProfileCoefficient S b e) (fockLetter (e, b))

def profileSymbolContraction (S : Profile ι) (a : (ι × ι) × Bool) : ProfileStarLetter → Matrix ι ι ℂ
  | .diagonal _ => 0
  | .circular b => if a.2 = b then circularProfileCoefficient S b a.1 else 0

theorem profileStarWordOperator_commutator (S : Profile ι) (a : ι → ℂ)
    (r : (ι × ι) × Bool) (c : ProfileStarLetter) :
    star (fockMatrixRightBranch (ι := ι) r) * profileStarWordOperator S a c =
      profileStarWordOperator S a c * star (fockMatrixRightBranch (ι := ι) r) +
        fockVacuumMatrixTensor (profileSymbolContraction S r c) := by
  classical
  cases c with
  | diagonal b =>
    simp only [profileStarWordOperator, profileSymbolContraction, fockVacuumMatrixTensor,
      scalarMatrixTensor_zero_left, add_zero, fockMatrixRightBranch, scalarMatrixTensor_star,
      Matrix.conjTranspose_one, ContinuousLinearMap.star_eq_adjoint, scalarMatrixTensor_mul, one_mul, mul_one]
  | circular b =>
    have hDelta : (∑ e : ι × ι, if r = (e, b) then
        fockVacuumMatrixTensor (α := ((ι × ι) × Bool)) (circularProfileCoefficient S b e) else 0) =
      fockVacuumMatrixTensor (α := ((ι × ι) × Bool))
        (if r.2 = b then circularProfileCoefficient S b r.1 else 0) := by
      rcases r with ⟨p, d⟩
      by_cases hd : d = b
      · subst d
        simp only [Prod.mk.injEq, and_true, ite_true, Finset.sum_ite_eq,
          Finset.mem_univ]
      · simp only [Prod.mk.injEq, hd, and_false, ite_false, Finset.sum_const_zero,
          fockVacuumMatrixTensor, scalarMatrixTensor_zero_left]
    change star (fockMatrixRightBranch (ι := ι) r) *
      (∑ e : ι × ι, scalarMatrixTensor (circularProfileCoefficient S b e) (fockLetter (e, b))) = _
    rw [Finset.mul_sum]
    simp_rw [fockMatrix_rightAnnihilation_letter_commutator]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hDelta]
    rfl

end EllipticLaw.Section5
