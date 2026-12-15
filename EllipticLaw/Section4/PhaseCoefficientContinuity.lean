module

public import EllipticLaw.Section4.PhasePolynomials
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Continuous coefficients and Cauchy bounds for the phase polynomials -/

@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem continuous_polynomial_product_coeff {P I : Type*} [TopologicalSpace P]
    (s : Finset I) (f : I → P → ℂ[X])
    (hf : ∀ i ∈ s, ∀ k : ℕ, Continuous (fun p => (f i p).coeff k)) :
    ∀ k : ℕ, Continuous (fun p => (∏ i ∈ s, f i p).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simpa only [Finset.prod_empty] using (continuous_const : Continuous (fun _ : P => (1 : ℂ[X]).coeff k))
  | @insert i s hi ih =>
    intro k
    simp_rw [Finset.prod_insert hi, Polynomial.coeff_mul]
    apply continuous_finset_sum
    intro j hj
    exact (hf i (Finset.mem_insert_self i s) j.1).mul
      (ih (fun a ha => hf a (Finset.mem_insert_of_mem ha)) j.2)

theorem phasePolynomial_coeff_continuous {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace P] (w : P → PermutationPhases ι) (a : P → ι → ℂ)
    (Y : P → Matrix ι ι ℂ)
    (hw : ∀ σ, Continuous (fun p => (w p).coeff σ))
    (ha : ∀ i, Continuous (fun p => a p i))
    (hY : ∀ i j, Continuous (fun p => Y p i j)) (k : ℕ) :
    Continuous (fun p => (phasePolynomial (w p) (a p) (Y p)).coeff k) := by
  simp_rw [phasePolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
  apply continuous_finset_sum
  intro σ _
  apply (hw σ).mul
  apply continuous_polynomial_product_coeff
  intro i _ l
  by_cases hi : σ i = i
  · simp only [polynomialEntry, if_pos hi, Polynomial.coeff_sub, Polynomial.coeff_C]
    split_ifs <;> fun_prop
  · simp only [polynomialEntry, if_neg hi, Polynomial.coeff_neg, Polynomial.coeff_C]
    split_ifs <;> fun_prop

def phaseRootRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) : ℝ :=
  1 + ∑ k ∈ Finset.range (Fintype.card ι), ‖(phasePolynomial w a Y).coeff k‖

theorem phaseRootRadius_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) : 0 ≤ phaseRootRadius w a Y := by
  unfold phaseRootRadius
  positivity

theorem phasePolynomial_root_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (a : ι → ℂ) (Y : Matrix ι ι ℂ) {z : ℂ}
    (hz : z ∈ (phasePolynomial w a Y).roots) : ‖z‖ ≤ phaseRootRadius w a Y := by
  let p := phasePolynomial w a Y
  have hRoot : p.IsRoot z := (Polynomial.mem_roots (phasePolynomial_monic w a Y).ne_zero).mp hz
  have hC := hRoot.norm_lt_cauchyBound (phasePolynomial_monic w a Y).ne_zero
  have hSup : (Finset.range p.natDegree).sup (fun k => ‖p.coeff k‖₊) ≤
      ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖₊ := by
    apply Finset.sup_le
    intro k hk
    exact Finset.single_le_sum (f := fun j => ‖p.coeff j‖₊) (fun j _ => bot_le) hk
  have hSup' : (((Finset.range p.natDegree).sup (fun k => ‖p.coeff k‖₊) : NNReal) : ℝ) ≤
      ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
    simpa using! (NNReal.coe_le_coe.mpr hSup)
  have hC' : ‖z‖ < (p.cauchyBound : ℝ) := by exact_mod_cast hC
  have hMonic : p.leadingCoeff = 1 := (phasePolynomial_monic w a Y)
  simp only [Polynomial.cauchyBound, hMonic, nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one] at hC'
  have hDegree : p.natDegree = Fintype.card ι := phasePolynomial_natDegree w a Y
  unfold phaseRootRadius
  rw [← hDegree]
  linarith

end EllipticLaw.Section4
