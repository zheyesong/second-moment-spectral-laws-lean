module

public import EllipticLaw.Section4.EvenQuadrupleRows
public import EllipticLaw.Appendix.TensorMoments

/-! # Factoring a four-factor row product over independent coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowFirstCount (v : Fin 4 → ι) (j : ι) : ℕ :=
  (if v 0 = j then 1 else 0) + (if v 1 = j then 1 else 0)

def rowSecondCount (v : Fin 4 → ι) (j : ι) : ℕ :=
  (if v 2 = j then 1 else 0) + (if v 3 = j then 1 else 0)

theorem row_counts_sum (v : Fin 4 → ι) (j : ι) :
    rowFirstCount v j + rowSecondCount v j = quadrupleMultiplicity v j := by
  rw [quadrupleMultiplicity_four]
  unfold rowFirstCount rowSecondCount
  omega

theorem row_counts_le_two (v : Fin 4 → ι) (j : ι) : rowFirstCount v j ≤ 2 ∧ rowSecondCount v j ≤ 2 := by
  unfold rowFirstCount rowSecondCount
  split_ifs <;> omega

def rowFourFactor (e : ι → ℂ → ℂ) (v : Fin 4 → ι) (j : ι) (z : ℂ) : ℂ :=
  (if v 0 = j then e j z else 1) * (if v 1 = j then e j z else 1) *
    (if v 2 = j then conj (e j z) else 1) * (if v 3 = j then conj (e j z) else 1)

def rowFourValue (e : ι → ℂ → ℂ) (v : Fin 4 → ι) (x : ι → ℂ) : ℂ :=
  e (v 0) (x (v 0)) * e (v 1) (x (v 1)) * conj (e (v 2) (x (v 2))) * conj (e (v 3) (x (v 3)))

theorem rowFourFactor_eq_mixed (e : ι → ℂ → ℂ) (v : Fin 4 → ι) (j : ι) (z : ℂ) :
    rowFourFactor e v j z = e j z ^ rowFirstCount v j * conj (e j z) ^ rowSecondCount v j := by
  unfold rowFourFactor rowFirstCount rowSecondCount
  split_ifs <;> simp only [zero_add, add_zero, show (1 : ℕ) + 1 = 2 by decide,
    pow_zero, pow_one, pow_two, one_mul, mul_one] <;> ring

theorem rowFourValue_eq_product (e : ι → ℂ → ℂ) (v : Fin 4 → ι) (x : ι → ℂ) :
    rowFourValue e v x = ∏ j, rowFourFactor e v j (x j) := by
  simp only [rowFourFactor, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true, rowFourValue]

theorem rowFourValue_integral (μ : ι → Measure ℂ) [∀ i, SigmaFinite (μ i)]
    (e : ι → ℂ → ℂ) (v : Fin 4 → ι) :
    (∫ x, rowFourValue e v x ∂Measure.pi μ) = ∏ j, ∫ z, rowFourFactor e v j z ∂μ j := by
  simp_rw [rowFourValue_eq_product]
  exact integral_fintype_prod_eq_prod _

theorem rowFourValue_integrable (μ : ι → Measure ℂ) [∀ i, SigmaFinite (μ i)]
    (e : ι → ℂ → ℂ) (v : Fin 4 → ι)
    (hi : ∀ j, Integrable (fun z => e j z ^ rowFirstCount v j * conj (e j z) ^ rowSecondCount v j) (μ j)) :
    Integrable (rowFourValue e v) (Measure.pi μ) := by
  have hh := Integrable.fintype_prod_dep (fun j => hi j)
  apply hh.congr
  filter_upwards [] with x
  rw [rowFourValue_eq_product]
  exact Finset.prod_congr rfl (fun j _ => (rowFourFactor_eq_mixed e v j (x j)).symm)

theorem sum_quadrupleMultiplicity (v : Fin 4 → ι) : (∑ j, quadrupleMultiplicity v j) = 4 := by
  simp_rw [quadrupleMultiplicity_sum]
  rw [Finset.sum_comm]
  simp

end EllipticLaw.Section4
