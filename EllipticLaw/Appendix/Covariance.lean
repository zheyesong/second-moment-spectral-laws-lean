module

public import EllipticLaw.Basic

/-!
# Appendix A.5: exact covariance repair

The full approximation construction is not proved here. These lemmas verify its
algebraic covariance repair and the finite-coordinate calculation that preserves
`τ` and `κ` when real covariance is preserved.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace EllipticLaw

/-- The covariance of the uniform ellipsoid mixed into the approximating law. -/
def repairCovariance {ι : Type*} (Γ Γm : Matrix ι ι ℝ) (ω : ℝ) : Matrix ι ι ℝ :=
  Γm + ω⁻¹ • (Γ - Γm)

/-- The last mixture has exactly the prescribed covariance, not just a limit. -/
theorem covariance_mixture_exact {ι : Type*} (Γ Γm : Matrix ι ι ℝ)
    {ω : ℝ} (hω : ω ≠ 0) :
    (1 - ω) • Γm + ω • repairCovariance Γ Γm ω = Γ := by
  ext i j
  simp only [repairCovariance, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The positivity calculation behind `Γ_m^♯` in A.5, on one quadratic form. -/
theorem repaired_quadratic_lower_bound {ell h q qm : ℝ}
    (hell : 0 < ell) (hh : 0 < h)
    (hqm : 3 * ell / 4 ≤ qm) (hdiff : |q - qm| ≤ h) :
    ell / 2 ≤ qm + (4 * h / ell)⁻¹ * (q - qm) := by
  have hb : -h ≤ q - qm := (abs_le.mp hdiff).1
  have hi : (4 * h / ell)⁻¹ = ell / (4 * h) := by field_simp
  rw [hi]
  have hpos : 0 ≤ ell / (4 * h) := le_of_lt (div_pos hell (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hb hpos
  have heq : ell / (4 * h) * (-h) = -ell / 4 := by field_simp
  rw [heq] at hmul
  linarith

def coordinateLinearForm {ι : Type*} [Fintype ι] (a : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ i, a i * (x i : ℂ)

theorem coordinateLinearForm_mul {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → ℝ) :
    coordinateLinearForm a x * coordinateLinearForm b x =
      ∑ i, ∑ j, (a i * b j) * ((x i * x j : ℝ) : ℂ) := by
  unfold coordinateLinearForm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul]
  ring

/-- The same real-coordinate product moments give the same moment of any two
complex linear forms. This applies to `UV`, and to `U conj(V)` by conjugating `b`.

The real moments are cast into `ℂ` inside the integrals, avoiding implicit
changes between real and complex Bochner integration.
-/
theorem linear_pair_moment_of_covariance
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    (μ : Measure Ω) (ν : Measure Ω') (W : Ω → ι → ℝ) (W' : Ω' → ι → ℝ)
    (hW : ∀ i j, Integrable (fun x => ((W x i * W x j : ℝ) : ℂ)) μ)
    (hW' : ∀ i j, Integrable (fun x => ((W' x i * W' x j : ℝ) : ℂ)) ν)
    (hcov : ∀ i j, (∫ x, ((W x i * W x j : ℝ) : ℂ) ∂μ) =
      ∫ x, ((W' x i * W' x j : ℝ) : ℂ) ∂ν)
    (a b : ι → ℂ) :
    (∫ x, coordinateLinearForm a (W x) * coordinateLinearForm b (W x) ∂μ) =
      ∫ x, coordinateLinearForm a (W' x) * coordinateLinearForm b (W' x) ∂ν := by
  simp_rw [coordinateLinearForm_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hW i j).const_mul (a i * b j))),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hW' i j).const_mul (a i * b j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hW i j).const_mul (a i * b j)),
    integral_finsetSum _ (fun j _ => (hW' i j).const_mul (a i * b j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_const_mul, hcov]

end EllipticLaw
