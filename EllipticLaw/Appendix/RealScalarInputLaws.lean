module

public import EllipticLaw.Appendix.RealProductCoordinateLaw

/-! # Admissible reciprocal and diagonal laws from any normalized real scalar law -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem realCoordinateLabel_one_faithful : Function.Injective (realCoordinateLabel 1 0) := by
  intro x y h
  have hh : x 0 = y 0 := Complex.ofReal_injective (by simpa only [realCoordinateLabel_apply] using! h)
  ext i
  fin_cases i
  exact hh

theorem realCoordinateLabel_pair_faithful :
    Function.Injective (fun x : Coordinates 2 => (realCoordinateLabel 2 0 x, realCoordinateLabel 2 1 x)) := by
  intro x y h
  have h0 : x 0 = y 0 := Complex.ofReal_injective
    (by simpa only [realCoordinateLabel_apply] using! congrArg Prod.fst h)
  have h1 : x 1 = y 1 := Complex.ofReal_injective
    (by simpa only [realCoordinateLabel_apply] using! congrArg Prod.snd h)
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem realCoordinateLabel_conj (d : ℕ) (i : Fin d) (x : Coordinates d) :
    conj (realCoordinateLabel d i x) = realCoordinateLabel d i x := by
  simp only [realCoordinateLabel_apply, Complex.conj_ofReal]

def RealScalarLaw.toPairLaw (L : RealScalarLaw) : PairLaw where
  dim := 2
  dim_pos := by decide
  dim_le_four := by decide
  law := realProductCoordinateLaw L.law 2
  probability := inferInstance
  U := realCoordinateLabel 2 0
  V := realCoordinateLabel 2 1
  faithful := realCoordinateLabel_pair_faithful
  bounded_density := realProductCoordinateLaw_bounded_density L.law L.bounded_density 2
  integrable_U := L.coordinateLabel_integrable 2 0
  integrable_V := L.coordinateLabel_integrable 2 1
  centered_U := L.coordinateLabel_mean 2 0
  centered_V := L.coordinateLabel_mean 2 1
  square_integrable_U := L.coordinateLabel_square_integrable 2 0
  square_integrable_V := L.coordinateLabel_square_integrable 2 1
  variance_U := L.coordinateLabel_secondMoment 2 0
  variance_V := L.coordinateLabel_secondMoment 2 1
  mixed_integrable := L.coordinatePair_mixed_integrable
  tau_lt_one := by rw [L.coordinatePair_product_mean]; norm_num
  kappa_lt_one := by simp_rw [realCoordinateLabel_conj]; rw [L.coordinatePair_product_mean]; norm_num

def RealScalarLaw.toDiagonalLaw (L : RealScalarLaw) : DiagonalLaw where
  dim := 1
  dim_pos := by decide
  dim_le_two := by decide
  law := realProductCoordinateLaw L.law 1
  probability := inferInstance
  label := realCoordinateLabel 1 0
  faithful := realCoordinateLabel_one_faithful
  bounded_density := realProductCoordinateLaw_bounded_density L.law L.bounded_density 1
  integrable_label := L.coordinateLabel_integrable 1 0
  centered := L.coordinateLabel_mean 1 0
  square_integrable := L.coordinateLabel_square_integrable 1 0
  variance := L.coordinateLabel_secondMoment 1 0

theorem RealScalarLaw.toPairLaw_tau (L : RealScalarLaw) : L.toPairLaw.tau = 0 :=
  L.coordinatePair_product_mean

theorem RealScalarLaw.toPairLaw_kappa (L : RealScalarLaw) : L.toPairLaw.kappa = 0 := by
  change (∫ x, realCoordinateLabel 2 0 x * conj (realCoordinateLabel 2 1 x)
    ∂realProductCoordinateLaw L.law 2) = 0
  simp_rw [realCoordinateLabel_conj]
  exact L.coordinatePair_product_mean

theorem RealScalarLaw.coordinateLabel_fourth_not_integrable (L : RealScalarLaw)
    (hL : ¬ Integrable (fun x : ℝ => x ^ 4) L.law) (d : ℕ) (i : Fin d) :
    ¬ Integrable (fun x => ‖realCoordinateLabel d i x‖ ^ 4) (realProductCoordinateLaw L.law d) := by
  intro hi
  have hMP := realProductCoordinateLaw_eval_measurePreserving L.law d i
  apply hL
  rw [← hMP.map_eq]
  apply (integrable_map_measure (by fun_prop) hMP.measurable.aemeasurable).mpr
  have he : (fun x : Coordinates d => ‖realCoordinateLabel d i x‖ ^ 4) = (fun x => (x i) ^ 4) := by
    funext x
    rw [realCoordinateLabel_apply, Complex.norm_real, Real.norm_eq_abs]
    calc
      |x i| ^ 4 = (|x i| ^ 2) ^ 2 := by ring
      _ = ((x i) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (x i) ^ 4 := by ring
  rwa [he] at hi

theorem nonnegative_lintegral_top_of_not_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (hi : ¬ Integrable f μ) : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∞ := by
  by_contra ht
  apply hi
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hpos)).mpr (lt_top_iff_ne_top.mpr ht)

theorem RealScalarLaw.coordinateLabel_fourth_lintegral_top (L : RealScalarLaw)
    (hL : ¬ Integrable (fun x : ℝ => x ^ 4) L.law) (d : ℕ) (i : Fin d) :
    (∫⁻ x, ENNReal.ofReal (‖realCoordinateLabel d i x‖ ^ 4) ∂realProductCoordinateLaw L.law d) = ∞ := by
  apply nonnegative_lintegral_top_of_not_integrable _ _ ?_ (fun _ => by positivity)
    (L.coordinateLabel_fourth_not_integrable hL d i)
  simp_rw [realCoordinateLabel_apply]
  fun_prop

end EllipticLaw
