module

public import EllipticLaw.Appendix.CoefficientEnergy

/-! # Finite coefficient norms and injective finite-dimensional maps -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {ι : Type*} [Fintype ι]

def coefficientEnergy (a : ι → ℂ) : ℝ := ∑ i, ‖a i‖ ^ 2

theorem coefficientEnergy_nonneg (a : ι → ℂ) : 0 ≤ coefficientEnergy a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coefficientEnergy_le_card_mul_norm_sq (a : ι → ℂ) :
    coefficientEnergy a ≤ (Fintype.card ι : ℝ) * ‖a‖ ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg (a i)) (norm_le_pi_norm a i) 2)
  simpa only [coefficientEnergy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

theorem norm_sq_le_coefficientEnergy (a : ι → ℂ) : ‖a‖ ^ 2 ≤ coefficientEnergy a := by
  have he := coefficientEnergy_nonneg a
  have hr := Real.sq_sqrt he
  have hcoord : ∀ i, ‖a i‖ ≤ Real.sqrt (coefficientEnergy a) := by
    intro i
    have hi : ‖a i‖ ^ 2 ≤ coefficientEnergy a :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (a i), Real.sqrt_nonneg (coefficientEnergy a)]
  have hn := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg (coefficientEnergy a))).mpr hcoord
  nlinarith [norm_nonneg a, Real.sqrt_nonneg (coefficientEnergy a)]

theorem finiteDimensional_injective_norm_sq_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] F) (hT : Function.Injective T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : E, ‖a‖ ^ 2 ≤ C * ‖T a‖ ^ 2 ∧ ‖T a‖ ^ 2 ≤ C * ‖a‖ ^ 2 := by
  obtain ⟨K, _hK, hanti⟩ := T.injective_iff_antilipschitz.mp hT
  let S := T.toContinuousLinearMap
  let C := max ((K : ℝ) ^ 2) (‖S‖ ^ 2) + 1
  refine ⟨C, by dsimp [C]; positivity, fun a => ?_⟩
  have hl : ‖a‖ ≤ (K : ℝ) * ‖T a‖ := by
    simpa only [map_zero, dist_zero_right] using hanti.le_mul_dist a 0
  have hu : ‖T a‖ ≤ ‖S‖ * ‖a‖ := S.le_opNorm a
  have hls : ‖a‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖T a‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg a) hl 2
  have hus : ‖T a‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖a‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (T a)) hu 2
  constructor
  · exact hls.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [le_max_left ((K : ℝ) ^ 2) (‖S‖ ^ 2)]) (sq_nonneg _))
  · exact hus.trans (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith [le_max_right ((K : ℝ) ^ 2) (‖S‖ ^ 2)]) (sq_nonneg _))

theorem finiteCoefficient_injective_norm_sq_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : (ι → ℂ) →ₗ[ℂ] F) (hT : Function.Injective T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ι → ℂ,
      coefficientEnergy a ≤ C * ‖T a‖ ^ 2 ∧ ‖T a‖ ^ 2 ≤ C * coefficientEnergy a := by
  obtain ⟨A, hA, hbounds⟩ := finiteDimensional_injective_norm_sq_bounds T hT
  let C := (Fintype.card ι + 1 : ℝ) * A
  have hcard : (1 : ℝ) ≤ Fintype.card ι + 1 := by linarith [Nat.cast_nonneg (Fintype.card ι) (α := ℝ)]
  have hAC : A ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by dsimp [C]; positivity, fun a => ?_⟩
  constructor
  · calc
      coefficientEnergy a ≤ (Fintype.card ι : ℝ) * ‖a‖ ^ 2 := coefficientEnergy_le_card_mul_norm_sq a
      _ ≤ (Fintype.card ι : ℝ) * (A * ‖T a‖ ^ 2) := by gcongr; exact (hbounds a).1
      _ ≤ C * ‖T a‖ ^ 2 := by dsimp [C]; nlinarith [sq_nonneg ‖T a‖]
  · exact ((hbounds a).2.trans (mul_le_mul_of_nonneg_left (norm_sq_le_coefficientEnergy a) hA.le)).trans
      (mul_le_mul_of_nonneg_right hAC (coefficientEnergy_nonneg a))

end EllipticLaw
