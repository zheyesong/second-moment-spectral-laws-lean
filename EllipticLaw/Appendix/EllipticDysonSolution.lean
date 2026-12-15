module

public import EllipticLaw.Appendix.EllipticDysonScalar

/-! # Positive solutions of the two-by-two elliptic Dyson equations -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure EllipticDysonSolution (ρ : ℝ) (z : ℂ) (η : ℝ) where
  v : ℝ
  b : ℂ
  v_pos : 0 < v
  diagonal : v/(v^2+Complex.normSq b) = η+v
  offDiagonal : b/((v^2+Complex.normSq b : ℝ):ℂ)+(ρ:ℂ)*conj b = -z

def ellipticDysonParameter (ρ : ℝ) (z : ℂ) (η : ℝ) : ℝ :=
  Classical.epsilon (fun r => r ∈ Set.Ioo (0:ℝ) 1 ∧ ellipticDysonScalar ρ z η r = 1)

theorem ellipticDysonParameter_spec {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    ellipticDysonParameter ρ z η ∈ Set.Ioo (0:ℝ) 1 ∧
      ellipticDysonScalar ρ z η (ellipticDysonParameter ρ z η) = 1 :=
  Classical.epsilon_spec (ellipticDysonScalar_exists_unique hρ hρ1 hη z).exists

def ellipticDysonV (ρ : ℝ) (z : ℂ) (η : ℝ) : ℝ :=
  η*ellipticDysonParameter ρ z η/(1-ellipticDysonParameter ρ z η)

def ellipticDysonB (ρ : ℝ) (z : ℂ) (η : ℝ) : ℂ :=
  let r := ellipticDysonParameter ρ z η
  ⟨-r*z.re/(1+ρ*r),-r*z.im/(1-ρ*r)⟩

theorem ellipticDyson_norm_identity {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) :
    (ellipticDysonV ρ z η)^2+Complex.normSq (ellipticDysonB ρ z η) =
      ellipticDysonParameter ρ z η := by
  let r := ellipticDysonParameter ρ z η
  have hr := ellipticDysonParameter_spec hρ hρ1 hη z
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  have hplus := (dysonRatio_denominator_pos ha ⟨hr.1.1.le,hr.1.2⟩).ne'
  have hminus : 1-ρ*r ≠ 0 := by
    have hh := (dysonRatio_numerator_pos ha ⟨hr.1.1.le,hr.1.2⟩).ne'
    exact hh
  have hunit : 1-r ≠ 0 := (sub_pos.mpr hr.1.2).ne'
  have he : (ellipticDysonV ρ z η)^2+Complex.normSq (ellipticDysonB ρ z η) =
      r*ellipticDysonScalar ρ z η r := by
    dsimp [ellipticDysonV, ellipticDysonB, ellipticDysonScalar, dysonRatio]
    simp only [← pow_two]
    change (η*r/(1-r))^2+((-r*z.re/(1+ρ*r))^2+(-r*z.im/(1-ρ*r))^2) =
      r*(η^2*(r/(1+(-1)*r)^2)+z.re^2*(r/(1+ρ*r)^2)+z.im^2*(r/(1+(-ρ)*r)^2))
    simp only [neg_mul, one_mul, ← sub_eq_add_neg]
    field_simp [hunit,hplus,hminus]
    <;> ring
  rw [he,hr.2,mul_one]

def ellipticDysonSolution {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) : EllipticDysonSolution ρ z η where
  v := ellipticDysonV ρ z η
  b := ellipticDysonB ρ z η
  v_pos := by
    have hr := ellipticDysonParameter_spec hρ hρ1 hη z
    exact div_pos (mul_pos hη hr.1.1) (sub_pos.mpr hr.1.2)
  diagonal := by
    rw [ellipticDyson_norm_identity hρ hρ1 hη]
    have hr := ellipticDysonParameter_spec hρ hρ1 hη z
    dsimp [ellipticDysonV]
    field_simp [hr.1.1.ne', (sub_pos.mpr hr.1.2).ne']
    <;> ring
  offDiagonal := by
    rw [ellipticDyson_norm_identity hρ hρ1 hη]
    have hr := ellipticDysonParameter_spec hρ hρ1 hη z
    have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
    have hp := (dysonRatio_denominator_pos ha ⟨hr.1.1.le,hr.1.2⟩).ne'
    have hm := (dysonRatio_numerator_pos ha ⟨hr.1.1.le,hr.1.2⟩).ne'
    apply Complex.ext
    · simp [ellipticDysonB, Complex.div_re, Complex.normSq_ofReal]
      field_simp [hr.1.1.ne',hp,mul_comm]
      <;> ring
    · simp [ellipticDysonB, Complex.div_im, Complex.normSq_ofReal]
      field_simp [hr.1.1.ne',hm,mul_comm]
      <;> ring

theorem EllipticDysonSolution.denominator_eq {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) (hη : 0 < η) :
    s.v^2+Complex.normSq s.b = s.v/(η+s.v) := by
  have hd : 0 < s.v^2+Complex.normSq s.b :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos s.v_pos) (Complex.normSq_nonneg _)
  apply (eq_div_iff (add_pos hη s.v_pos).ne').mpr
  have hh := (div_eq_iff hd.ne').mp s.diagonal
  nlinarith

theorem EllipticDysonSolution.v_lt_one {ρ η : ℝ} {z : ℂ}
    (s : EllipticDysonSolution ρ z η) (hη : 0 < η) : s.v < 1 := by
  have hr : s.v/(η+s.v) < 1 := (div_lt_one (add_pos hη s.v_pos)).mpr (by linarith)
  rw [← s.denominator_eq hη] at hr
  nlinarith [Complex.normSq_nonneg s.b,s.v_pos]

theorem ellipticDysonV_bounds {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) : 0 < ellipticDysonV ρ z η ∧ ellipticDysonV ρ z η < 1 :=
  ⟨(ellipticDysonSolution hρ hρ1 hη z).v_pos,
    (ellipticDysonSolution hρ hρ1 hη z).v_lt_one hη⟩

end EllipticLaw
