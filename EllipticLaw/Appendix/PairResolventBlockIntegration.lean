module

public import EllipticLaw.Appendix.ResolventBlockIntegration
public import EllipticLaw.Appendix.SparseHermitianBlocks

/-! # The square-root profile error for a reciprocal pair block -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

theorem scaled_pair_atom_covariance (μ : Measure Ω) (i j : ι)
    (f u v : Ω → ℂ) (r : ℝ) :
    (∫ x, (-(r:ℂ)*f x) • (-(r:ℂ) • hermitianPairAtom i j (u x) (v x)) ∂μ) =
      ((r^2:ℝ):ℂ) • (∫ x, f x • hermitianPairAtom i j (u x) (v x) ∂μ) := by
  have he : (fun x => (-(r:ℂ)*f x) • (-(r:ℂ) • hermitianPairAtom i j (u x) (v x))) =
      (fun x => ((r^2:ℝ):ℂ) • (f x • hermitianPairAtom i j (u x) (v x))) := by
    funext x
    simp only [smul_smul]
    congr 1
    push_cast
    ring
  rw [he,integral_smul]

theorem bounded_pair_atom_integration (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (hH : H.IsHermitian) (i j : ι)
    (f u v : Ω → ℂ) (hfm : AEStronglyMeasurable f μ)
    (hAtom : AEStronglyMeasurable (fun x => hermitianPairAtom i j (u x) (v x)) μ)
    (hf0 : (∫ x, f x ∂μ) = 0) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M)
    (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ M) {ξ : ℂ} (hξ : 0 < ξ.im)
    (hRm : AEStronglyMeasurable (fun x => hermitianResolvent
      (H+(-(Real.sqrt s:ℂ)) • hermitianPairAtom i j (u x) (v x)) ξ) μ) :
    let R := fun x => hermitianResolvent
      (H+(-(Real.sqrt s:ℂ)) • hermitianPairAtom i j (u x) (v x)) ξ
    let C := (s:ℂ) • (∫ x, f x • hermitianPairAtom i j (u x) (v x) ∂μ)
    ‖(∫ x, (-(Real.sqrt s:ℂ)*f x) • R x ∂μ)+
      (∫ x, R x*C*R x ∂μ)‖ ≤ 48*M^3*s*Real.sqrt s/ξ.im^3 := by
  intro R C
  let r := Real.sqrt s
  let W := fun x => (-(r:ℂ)) • hermitianPairAtom i j (u x) (v x)
  let a := fun x => -(r:ℂ)*f x
  have hr : 0 ≤ r := Real.sqrt_nonneg s
  have hr2 : r^2 = s := Real.sq_sqrt hs
  have hWm : AEStronglyMeasurable W μ := by
    simpa only [W,Pi.smul_apply] using! hAtom.const_smul (-(r:ℂ))
  have hW : ∀ x, (W x).IsHermitian := by
    intro x
    exact (hermitianPairAtom_isHermitian i j (u x) (v x)).smul (by
      simp [IsSelfAdjoint])
  have ham : AEStronglyMeasurable a μ := aestronglyMeasurable_const.mul hfm
  have ha0 : (∫ x, a x ∂μ) = 0 := by
    dsimp [a]
    rw [integral_const_mul,hf0,mul_zero]
  have ha : ∀ᵐ x ∂μ, ‖a x‖ ≤ r*M := by
    filter_upwards [hf] with x hx
    simpa only [a,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using!
      mul_le_mul_of_nonneg_left hx hr
  have hbound : ∀ᵐ x ∂μ, ‖W x‖ ≤ 4*r*M := by
    filter_upwards [hu,hv] with x hx hy
    dsimp only [W]
    rw [norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    have hh := hermitianPairAtom_norm_le i j (u x) (v x)
    have hh' : ‖hermitianPairAtom i j (u x) (v x)‖ ≤ 4*M := by nlinarith
    exact (mul_le_mul_of_nonneg_left hh' hr).trans_eq (by ring)
  have hh := bounded_resolvent_block_integration μ H hH W hWm hW a ham ha0
    (mul_nonneg hr hM) (by positivity) ha hbound hξ hRm
  have hC : (∫ x, a x • W x ∂μ) = C := by
    dsimp only [a,W,C]
    rw [scaled_pair_atom_covariance,hr2]
  rw [hC] at hh
  apply hh.trans_eq
  congr 1
  calc
    3*(r*M)*(4*r*M)^2 = 48*M^3*(r^2)*r := by ring
    _ = _ := by rw [hr2]

end EllipticLaw
