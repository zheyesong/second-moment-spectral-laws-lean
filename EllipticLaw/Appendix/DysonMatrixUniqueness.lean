module

public import EllipticLaw.Appendix.EllipticDysonMatrix

/-! # Identifying the nonnegative positive-height matrix branch -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem dysonCompanion_reference_mul (v : ℝ) (b : ℂ) :
    dysonCompanionBlock v b*dysonReferenceBlock v b =
      (-(v^2+Complex.normSq b : ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a c
  fin_cases a <;> fin_cases c <;> apply Complex.ext <;>
    simp [dysonReferenceBlock,dysonCompanionBlock,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,Complex.normSq_apply,pow_two] <;> ring

theorem dyson_matrix_root_denominator_pos (ρ η v : ℝ) (z b : ℂ)
    (hroot : dysonReferenceBlock v b*(spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
      ellipticCovarianceMap (ρ:ℂ) (dysonReferenceBlock v b))=1) :
    0 < v^2+Complex.normSq b := by
  by_contra h
  have hbnonneg := Complex.normSq_nonneg b
  have hv0 : v=0 := by nlinarith [sq_nonneg v]
  have hb0 : b=0 := Complex.normSq_eq_zero.mp (by nlinarith [sq_nonneg v])
  have hzero : dysonReferenceBlock v b=0 := by
    ext a c
    fin_cases a <;> fin_cases c <;> simp [dysonReferenceBlock,hv0,hb0]
  rw [hzero,Matrix.zero_mul] at hroot
  exact zero_ne_one hroot

theorem dyson_matrix_root_scalar_equations (ρ η v : ℝ) (z b : ℂ)
    (hroot : dysonReferenceBlock v b*(spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
      ellipticCovarianceMap (ρ:ℂ) (dysonReferenceBlock v b))=1) :
    v/(v^2+Complex.normSq b)=η+v ∧
      b/((v^2+Complex.normSq b : ℝ):ℂ)+(ρ:ℂ)*conj b = -z := by
  let d := v^2+Complex.normSq b
  let M := dysonReferenceBlock v b
  let B := ((-(d:ℂ))⁻¹) • dysonCompanionBlock v b
  let A := spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-ellipticCovarianceMap (ρ:ℂ) M
  have hd : (-(d:ℂ)) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (dyson_matrix_root_denominator_pos ρ η v z b hroot).ne')
  have hleft : B*M=1 := by
    dsimp only [B,M]
    rw [Matrix.smul_mul,dysonCompanion_reference_mul,smul_smul]
    change ((-(d:ℂ))⁻¹*(-(d:ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ)=1
    rw [inv_mul_cancel₀ hd,one_smul]
  have heq : A=B := by
    calc
      _ = 1*A := (one_mul A).symm
      _ = (B*M)*A := by rw [hleft]
      _ = B*(M*A) := mul_assoc _ _ _
      _ = B := by rw [hroot,mul_one]
  have h00 : -(η:ℂ)*Complex.I-(v:ℂ)*Complex.I = (-(d:ℂ))⁻¹*((v:ℂ)*Complex.I) := by
    have hh := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 0) heq
    simpa [A,B,M,spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,dysonCompanionBlock,
      Matrix.one_apply] using! hh
  have h01 : z-(ρ:ℂ)*(-conj b)=( -(d:ℂ))⁻¹*b := by
    have hh := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ => T 0 1) heq
    simpa [A,B,M,spectralShiftBlock,ellipticCovarianceMap,dysonReferenceBlock,dysonCompanionBlock,
      Matrix.one_apply] using! hh
  have hinv : (-(d:ℂ))⁻¹=(((-d)⁻¹:ℝ):ℂ) := by simp
  rw [hinv] at h00
  have him := congrArg Complex.im h00
  simp only [Complex.sub_im,Complex.neg_im,Complex.neg_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero,zero_add,inv_neg] at him
  constructor
  · change v/d=η+v
    rw [div_eq_mul_inv]
    nlinarith
  · change b/(d:ℂ)+(ρ:ℂ)*conj b = -z
    simp only [inv_neg,div_eq_mul_inv] at h01 ⊢
    linear_combination h01

theorem dyson_matrix_root_values {ρ η v : ℝ} {z b : ℂ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hv : 0 ≤ v)
    (hroot : dysonReferenceBlock v b*(spectralShiftBlock z-((η:ℂ)*Complex.I) • 1-
      ellipticCovarianceMap (ρ:ℂ) (dysonReferenceBlock v b))=1) :
    v=ellipticDysonV ρ z η ∧ b=ellipticDysonB ρ z η := by
  obtain ⟨hdiag,hoff⟩ := dyson_matrix_root_scalar_equations ρ η v z b hroot
  have hvpos : 0 < v := by
    by_contra h
    have hv0 : v=0 := le_antisymm (le_of_not_gt h) hv
    rw [hv0,zero_div,add_zero] at hdiag
    linarith
  let s : EllipticDysonSolution ρ z η := ⟨v,b,hvpos,hdiag,hoff⟩
  exact s.values_eq hρ hρ1 hη

end EllipticLaw
