module

public import EllipticLaw.Section4.PositiveDysonEquations
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Strict contraction of a damped logarithmic exponential sum -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

def dampedLogSum (η : ℝ) (w a : ι → ℝ) : ℝ := Real.log (η + ∑ j, w j * Real.exp (a j))

def dampedLogFactor (η M B : ℝ) : ℝ := (M * Real.exp B) / (η + M * Real.exp B)

theorem dampedLogFactor_nonneg {η M B : ℝ} (hη : 0 < η) (hM : 0 ≤ M) :
    0 ≤ dampedLogFactor η M B := by unfold dampedLogFactor; positivity

theorem dampedLogFactor_lt_one {η M B : ℝ} (hη : 0 < η) (hM : 0 ≤ M) :
    dampedLogFactor η M B < 1 := by
  unfold dampedLogFactor
  apply (div_lt_one (by positivity : 0 < η + M * Real.exp B)).mpr
  linarith

theorem dampedLogSum_path_deriv (η : ℝ) (w a b : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun s => dampedLogSum η w (fun j => a j + s * (b j - a j)))
      ((∑ j, w j * Real.exp (a j + t * (b j - a j)) * (b j - a j)) /
        (η + ∑ j, w j * Real.exp (a j + t * (b j - a j)))) t := by
  have hd (j : ι) : HasDerivAt (fun s => w j * Real.exp (a j + s * (b j - a j)))
      (w j * Real.exp (a j + t * (b j - a j)) * (b j - a j)) t := by
    have hh := ((((hasDerivAt_id t).mul_const (b j - a j)).const_add (a j)).exp).const_mul (w j)
    simp only [id_eq, one_mul] at hh
    convert hh using 1 <;> (first | rfl | ring)
  have hg : 0 < η + ∑ j, w j * Real.exp (a j + t * (b j - a j)) :=
    add_pos_of_pos_of_nonneg hη (Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le))
  have hh := ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).const_add η).log hg.ne'
  exact hh

theorem dampedLogSum_path_deriv_bound (w a b : ι → ℝ) {η M B d t : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hη : 0 < η) (hM : 0 ≤ M) (hwt : (∑ j, w j) ≤ M)
    (ha : ∀ j, a j ≤ B) (hb : ∀ j, b j ≤ B) (hd : 0 ≤ d)
    (hab : ∀ j, |b j - a j| ≤ d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ j, w j * Real.exp (a j + t * (b j - a j)) * (b j - a j)) /
      (η + ∑ j, w j * Real.exp (a j + t * (b j - a j)))| ≤ dampedLogFactor η M B * d := by
  let A := ∑ j, w j * Real.exp (a j + t * (b j - a j))
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
  have hden : 0 < η + A := by linarith
  have hpath (j : ι) : a j + t * (b j - a j) ≤ B := by
    have hh := mul_le_mul_of_nonneg_left (ha j) (by linarith [ht.2] : 0 ≤ 1 - t)
    have hh' := mul_le_mul_of_nonneg_left (hb j) ht.1
    nlinarith
  have hAB : A ≤ M * Real.exp B := by
    calc
      _ ≤ ∑ j, w j * Real.exp B := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpath j)) (hw j)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hwt (Real.exp_pos B).le
  have hder : |∑ j, w j * Real.exp (a j + t * (b j - a j)) * (b j - a j)| ≤ A * d := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ = ∑ j, (w j * Real.exp (a j + t * (b j - a j))) * |b j - a j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hw j) (Real.exp_pos _).le)]
      _ ≤ ∑ j, (w j * Real.exp (a j + t * (b j - a j))) * d := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hab j) (mul_nonneg (hw j) (Real.exp_pos _).le)
      _ = _ := by rw [← Finset.sum_mul]
  have hfrac : A / (η + A) ≤ dampedLogFactor η M B := by
    unfold dampedLogFactor
    apply (div_le_div_iff₀ hden (by positivity : 0 < η + M * Real.exp B)).mpr
    nlinarith
  change |(∑ j, w j * Real.exp (a j + t * (b j - a j)) * (b j - a j)) / (η + A)| ≤ _
  rw [abs_div, abs_of_pos hden]
  calc
    _ ≤ A * d / (η + A) := div_le_div_of_nonneg_right hder hden.le
    _ = (A / (η + A)) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hd

theorem dampedLogSum_lipschitz (w a b : ι → ℝ) {η M B d : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hη : 0 < η) (hM : 0 ≤ M) (hwt : (∑ j, w j) ≤ M)
    (ha : ∀ j, a j ≤ B) (hb : ∀ j, b j ≤ B) (hd : 0 ≤ d)
    (hab : ∀ j, |b j - a j| ≤ d) :
    |dampedLogSum η w b - dampedLogSum η w a| ≤ dampedLogFactor η M B * d := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t (_ : t ∈ Set.Icc (0 : ℝ) 1) => (dampedLogSum_path_deriv η w a b hw hη t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact dampedLogSum_path_deriv_bound w a b hw hη hM hwt ha hb hd hab ⟨ht.1, ht.2.le⟩)
  simpa only [Real.norm_eq_abs, one_mul, zero_mul, add_zero, add_sub_cancel] using hh

end EllipticLaw.Section4
