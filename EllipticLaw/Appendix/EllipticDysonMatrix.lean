module

public import EllipticLaw.Appendix.MatrixDysonBlocks
public import EllipticLaw.Appendix.EllipticDysonSolutionUniqueness

/-! # The scalar positive Dyson solution as a two-by-two resolvent

The finite Hermitization uses `z I - X`, so its off-diagonal reference entry
is the negative of the scalar solution's `b`.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def dysonReferenceBlock (v : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v:ℂ)*Complex.I,-b;-conj b,(v:ℂ)*Complex.I]

def dysonCompanionBlock (v : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v:ℂ)*Complex.I,b;conj b,(v:ℂ)*Complex.I]

theorem dysonReference_companion_mul (v : ℝ) (b : ℂ) :
    dysonReferenceBlock v b*dysonCompanionBlock v b =
      (-(v^2+Complex.normSq b : ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a c
  fin_cases a <;> fin_cases c <;> apply Complex.ext <;>
    simp [dysonReferenceBlock,dysonCompanionBlock,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,Complex.normSq_apply,pow_two] <;> ring

theorem EllipticDysonSolution.matrix_inverse_form {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) :
    spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
      ellipticCovarianceMap (ρ:ℂ) (dysonReferenceBlock s.v s.b) =
      ((-(s.v^2+Complex.normSq s.b : ℝ):ℂ)⁻¹) • dysonCompanionBlock s.v s.b := by
  let d := s.v^2+Complex.normSq s.b
  have hdiag : (s.v:ℂ)/(d:ℂ)=(η:ℂ)+(s.v:ℂ) := by exact_mod_cast s.diagonal
  have hoff : s.b/(d:ℂ)+(ρ:ℂ)*conj s.b = -z := s.offDiagonal
  have hconj := congrArg conj hoff
  simp only [map_add,map_div,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,map_neg] at hconj
  have h00 : -(η:ℂ)*Complex.I-(s.v:ℂ)*Complex.I =
      (-(d:ℂ))⁻¹*((s.v:ℂ)*Complex.I) := by
    simp only [inv_neg,div_eq_mul_inv] at hdiag ⊢
    linear_combination Complex.I*hdiag
  have h01 : z-(ρ:ℂ)*(-conj s.b) = (-(d:ℂ))⁻¹*s.b := by
    simp only [inv_neg,div_eq_mul_inv] at hoff ⊢
    linear_combination hoff
  have h10 : conj z-(ρ:ℂ)*(-s.b) = (-(d:ℂ))⁻¹*conj s.b := by
    simp only [inv_neg,div_eq_mul_inv,map_mul,map_inv₀,Complex.conj_ofReal] at hconj ⊢
    linear_combination hconj
  ext a c
  fin_cases a <;> fin_cases c
  · simpa [spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,dysonCompanionBlock,
      Matrix.one_apply,d] using! h00
  · simpa [spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,dysonCompanionBlock,
      Matrix.one_apply,d] using! h01
  · simpa [spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,dysonCompanionBlock,
      Matrix.one_apply,d] using! h10
  · simpa [spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,dysonCompanionBlock,
      Matrix.one_apply,d] using! h00

theorem EllipticDysonSolution.matrix_left_inverse {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) :
    dysonReferenceBlock s.v s.b*(spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
      ellipticCovarianceMap (ρ:ℂ) (dysonReferenceBlock s.v s.b)) = 1 := by
  rw [s.matrix_inverse_form,Matrix.mul_smul,dysonReference_companion_mul,smul_smul]
  have hd : (-(s.v^2+Complex.normSq s.b : ℝ):ℂ) ≠ 0 := by
    have hh : 0 < s.v^2+Complex.normSq s.b :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos s.v_pos) (Complex.normSq_nonneg _)
    exact neg_ne_zero.mpr (by exact_mod_cast hh.ne')
  rw [inv_mul_cancel₀ hd,one_smul]

theorem EllipticDysonSolution.matrix_effective_shift {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) :
    spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
      ellipticCovarianceMap (ρ:ℂ) (dysonReferenceBlock s.v s.b) =
      spectralShiftBlock (z+(ρ:ℂ)*conj s.b)-(((η+s.v:ℝ):ℂ)*Complex.I) • 1 := by
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,Matrix.one_apply] <;> ring

theorem EllipticDysonSolution.matrix_eq_resolvent {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) :
    dysonReferenceBlock s.v s.b = hermitianResolvent
      (spectralShiftBlock (z+(ρ:ℂ)*conj s.b)) (((η+s.v:ℝ):ℂ)*Complex.I) := by
  have hu : dysonReferenceBlock s.v s.b*
      (spectralShiftBlock (z+(ρ:ℂ)*conj s.b)-(((η+s.v:ℝ):ℂ)*Complex.I) • 1)=1 := by
    rw [← s.matrix_effective_shift]
    exact s.matrix_left_inverse
  exact (Matrix.inv_eq_left_inv hu).symm

theorem EllipticDysonSolution.matrix_norm_le {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) (hη : 0 < η) :
    ‖dysonReferenceBlock s.v s.b‖ ≤ 1/η := by
  rw [s.matrix_eq_resolvent]
  have hξ : 0 < ((((η+s.v:ℝ):ℂ)*Complex.I).im) := by
    simpa using! add_pos hη s.v_pos
  have hh := hermitianResolvent_norm_le (spectralShiftBlock (z+(ρ:ℂ)*conj s.b))
    (spectralShiftBlock_isHermitian _) hξ
  have hbound : ‖hermitianResolvent (spectralShiftBlock (z+(ρ:ℂ)*conj s.b))
      (((η+s.v:ℝ):ℂ)*Complex.I)‖ ≤ 1/(η+s.v) := by simpa using! hh
  exact hbound.trans (one_div_le_one_div_of_le hη (by linarith [s.v_pos]))

end EllipticLaw
