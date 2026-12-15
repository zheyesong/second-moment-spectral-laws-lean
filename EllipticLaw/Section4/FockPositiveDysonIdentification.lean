module

public import EllipticLaw.Section4.FockPencilChiral
public import EllipticLaw.Section4.FockGreenImaginaryPart
public import EllipticLaw.Section4.HermitizedMatrixEquations
public import EllipticLaw.Section4.PositiveDysonUniqueness

/-! # Identification of the actual Fock Green diagonal with the positive vector solution -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hermitizedMatrixPositiveDysonSolution (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η)
    (M : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ)
    (hM : (hermitizedDiagonalField d - (Complex.I * η) • 1 - hermitizedProfileSelfEnergy S M) * M = 1)
    (hpure : ∀ u, (M u u).re = 0) (hpos : ∀ u, 0 < (M u u).im) :
    PositiveDysonSolution S (fun i => Complex.normSq (d i)) η := by
  let u := hermitizedLeftImaginary M
  let v := hermitizedRightImaginary M
  let g := dysonG S v η
  let l := dysonL S u η
  have hg : ∀ i, 0 < g i := dysonG_pos hS (fun i => hpos (Sum.inr i)) hη
  have hl : ∀ i, 0 < l i := dysonL_pos hS (fun i => hpos (Sum.inl i)) hη
  have hden (i) : 0 < Complex.normSq (d i) + g i * l i :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos (hg i) (hl i))
  rw [hermitized_dyson_coefficient_real S d η M hpure] at hM
  refine { u := u
           v := v
           u_pos := fun i => hpos (Sum.inl i)
           v_pos := fun i => hpos (Sum.inr i)
           u_eq := ?_
           v_eq := ?_ }
  · intro i
    have h₁ := congrArg (fun K : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ => K (Sum.inl i) (Sum.inl i)) hM
    have h₂ := congrArg (fun K : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ => K (Sum.inr i) (Sum.inl i)) hM
    rw [hermitizedRealCoefficient_mul_left] at h₁
    rw [hermitizedRealCoefficient_mul_right] at h₂
    simp only [Matrix.one_apply, if_pos rfl, Sum.inr_ne_inl, ite_true, if_false] at h₁ h₂
    exact hermitized_scalar_system_im (d i) _ _ (g i) (l i) (hden i) h₁ h₂
  · intro i
    have h₁ := congrArg (fun K : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ => K (Sum.inr i) (Sum.inr i)) hM
    have h₂ := congrArg (fun K : Matrix (HermitizedSite ι) (HermitizedSite ι) ℂ => K (Sum.inl i) (Sum.inr i)) hM
    rw [hermitizedRealCoefficient_mul_right] at h₁
    rw [hermitizedRealCoefficient_mul_left] at h₂
    simp only [Matrix.one_apply, if_pos rfl, Sum.inl_ne_inr, ite_true, if_false] at h₁ h₂
    have hd : 0 < Complex.normSq (star (d i)) + l i * g i := by
      simpa only [Complex.star_def, Complex.normSq_conj, mul_comm] using hden i
    have hs := hermitized_scalar_system_im (star (d i)) (M (Sum.inr i) (Sum.inr i))
      (M (Sum.inl i) (Sum.inr i)) (l i) (g i) hd (by simpa only [add_comm] using h₁)
      (by simpa only [star_star, add_comm] using h₂)
    simpa only [Complex.star_def, Complex.normSq_conj, mul_comm, g, l, u, v,
      hermitizedLeftImaginary, hermitizedRightImaginary] using hs

variable [Nonempty ι]

def fockPositiveDysonSolution (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η) :
    PositiveDysonSolution S (fun i => Complex.normSq (d i)) η :=
  hermitizedMatrixPositiveDysonSolution S hS d hη (hermitizedFockGreenMatrix S d η)
    (hermitizedFockGreenMatrix_dyson S hS d hη)
    (hermitizedFockGreenMatrix_diag_re_zero S d hη)
    (hermitizedFockGreenMatrix_diag_im_pos S d hη)

theorem fockPositiveDysonSolution_eq_canonical (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η) :
    fockPositiveDysonSolution S hS d hη =
      canonicalPositiveDysonSolution S (fun i => Complex.normSq (d i)) hS
        (fun i => Complex.normSq_nonneg _) hη :=
  PositiveDysonSolution.unique _ _ hS (fun i => Complex.normSq_nonneg _) hη

theorem hermitizedFockGreenMatrix_left_eq_canonical (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η) (i : ι) :
    hermitizedFockGreenMatrix S d η (Sum.inl i) (Sum.inl i) =
      Complex.I * (canonicalPositiveDysonSolution S (fun j => Complex.normSq (d j)) hS
        (fun j => Complex.normSq_nonneg _) hη).u i := by
  rw [complex_eq_I_im_of_re_zero _ (hermitizedFockGreenMatrix_diag_re_zero S d hη _)]
  congr 1
  exact_mod_cast congrArg (fun D : PositiveDysonSolution S (fun j => Complex.normSq (d j)) η => D.u i)
    (fockPositiveDysonSolution_eq_canonical S hS d hη)

theorem hermitizedFockGreenMatrix_right_eq_canonical (S : Profile ι) (hS : ∀ i j, 0 ≤ S i j)
    (d : ι → ℂ) {η : ℝ} (hη : 0 < η) (i : ι) :
    hermitizedFockGreenMatrix S d η (Sum.inr i) (Sum.inr i) =
      Complex.I * (canonicalPositiveDysonSolution S (fun j => Complex.normSq (d j)) hS
        (fun j => Complex.normSq_nonneg _) hη).v i := by
  rw [complex_eq_I_im_of_re_zero _ (hermitizedFockGreenMatrix_diag_re_zero S d hη _)]
  congr 1
  exact_mod_cast congrArg (fun D : PositiveDysonSolution S (fun j => Complex.normSq (d j)) η => D.v i)
    (fockPositiveDysonSolution_eq_canonical S hS d hη)

end EllipticLaw.Section4
