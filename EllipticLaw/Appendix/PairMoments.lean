module

public import EllipticLaw.Model
public import EllipticLaw.Appendix.TensorMoments

/-!
# Appendix A.1: integrability of the pair factors

The four functions `1`, `U`, `V`, `UV` are square integrable under precisely the
assumptions in Theorem 1.2. Consequently all local Gram entries exist without
requiring separate fourth moments of `U` or `V`.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EllipticLaw

/-- Conjugation preserves complex `L²`. -/
theorem complex_memLp_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => conj (f x)) 2 μ := by
  exact hf.star

/-- All local Gram entries of square-integrable block factors are integrable. -/
theorem complex_gram_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * conj (g x)) μ := by
  exact hf.integrable_mul (complex_memLp_conj hg)

theorem PairLaw.memLp_U (P : PairLaw) : MemLp P.U 2 P.law :=
  (memLp_two_iff_integrable_sq_norm P.integrable_U.aestronglyMeasurable).mpr P.square_integrable_U

theorem PairLaw.memLp_V (P : PairLaw) : MemLp P.V 2 P.law :=
  (memLp_two_iff_integrable_sq_norm P.integrable_V.aestronglyMeasurable).mpr P.square_integrable_V

theorem PairLaw.memLp_UV (P : PairLaw) :
    MemLp (fun x => P.U x * P.V x) 2 P.law :=
  (memLp_two_iff_integrable_sq_norm
    (P.integrable_U.aestronglyMeasurable.mul P.integrable_V.aestronglyMeasurable)).mpr
    P.mixed_integrable

theorem PairLaw.integrable_UV (P : PairLaw) :
    Integrable (fun x => P.U x * P.V x) P.law :=
  P.memLp_UV.integrable (by norm_num)

theorem PairLaw.integrable_U_conjV (P : PairLaw) :
    Integrable (fun x => P.U x * conj (P.V x)) P.law :=
  complex_gram_integrable P.memLp_U P.memLp_V

theorem PairLaw.memLp_centeredProduct (P : PairLaw) :
    MemLp (fun x => P.U x * P.V x - P.tau) 2 P.law := by
  convert P.memLp_UV.sub (memLp_const P.tau) using 1

theorem PairLaw.centeredProduct_mean (P : PairLaw) :
    (∫ x, P.U x * P.V x - P.tau ∂P.law) = 0 := by
  rw [integral_sub P.integrable_UV (integrable_const _)]
  simp [PairLaw.tau]

def PairLaw.gamma (P : PairLaw) : ℝ := ∫ x, ‖P.U x * P.V x - P.tau‖ ^ 2 ∂P.law

theorem PairLaw.centeredProduct_square_integrable (P : PairLaw) :
    Integrable (fun x => ‖P.U x * P.V x - P.tau‖ ^ 2) P.law :=
  (memLp_two_iff_integrable_sq_norm P.memLp_centeredProduct.aestronglyMeasurable).mp
    P.memLp_centeredProduct

theorem PairLaw.gamma_nonneg (P : PairLaw) : 0 ≤ P.gamma :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- The elementary complex variance identity, with integrability obtained from
`L²` rather than assumed for the expanded expression. -/
theorem complex_variance_identity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) =
      (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖∫ y, f y ∂μ‖ ^ 2 := by
  let m : ℂ := ∫ y, f y ∂μ
  have hf1 : Integrable f μ := hf.integrable (by norm_num)
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hc : Integrable (fun _ : Ω => ‖m‖ ^ 2) μ := integrable_const _
  have hcross : Integrable (fun x => (f x * conj m).re) μ := by
    simpa only [RCLike.re_eq_complex_re] using (hf1.mul_const (conj m)).re
  have hcrossMean : (∫ x, (f x * conj m).re ∂μ) = ‖m‖ ^ 2 := by
    have h := integral_re (hf1.mul_const (conj m))
    simp only [RCLike.re_eq_complex_re] at h
    rw [h, integral_mul_const]
    change (m * conj m).re = _
    rw [← norm_sq_as_mul_conj]
    simp only [Complex.ofReal_re]
  calc
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) =
        ∫ x, ‖f x‖ ^ 2 + ‖m‖ ^ 2 - 2 * (f x * conj m).re ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, m]
    _ = (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
      have hsub := integral_sub (hf2.add hc) (hcross.const_mul 2)
      have hadd := integral_add hf2 hc
      simp only [Pi.add_apply] at hsub hadd
      rw [hsub, hadd, integral_const_mul, hcrossMean]
      simp only [integral_const, probReal_univ, one_smul]
      ring

/-- The exact centered-transposition variance appearing in (A.1). -/
theorem PairLaw.gamma_eq (P : PairLaw) :
    P.gamma = (∫ x, ‖P.U x * P.V x‖ ^ 2 ∂P.law) - ‖P.tau‖ ^ 2 :=
  complex_variance_identity P.memLp_UV

theorem DiagonalLaw.memLp_label (D : DiagonalLaw) : MemLp D.label 2 D.law :=
  (memLp_two_iff_integrable_sq_norm D.integrable_label.aestronglyMeasurable).mpr
    D.square_integrable

/-- Four possible factors contributed by one unordered pair in a permutation. -/
def pairFactor (P : PairLaw) (s : ℝ) (upper lower : Bool) (x : Coordinates P.dim) : ℂ :=
  (if upper then -(Real.sqrt s : ℂ) * P.U x else 1) *
    (if lower then -(Real.sqrt s : ℂ) * P.V x else 1)

theorem pairFactor_memLp (P : PairLaw) (s : ℝ) (upper lower : Bool) :
    MemLp (pairFactor P s upper lower) 2 P.law := by
  cases upper <;> cases lower
  · convert (memLp_const (1 : ℂ) : MemLp (fun _ : Coordinates P.dim => (1 : ℂ)) 2 P.law) using 1
    funext x
    simp [pairFactor]
  · convert P.memLp_V.const_mul (-(Real.sqrt s : ℂ)) using 1
    funext x
    simp [pairFactor]
  · convert P.memLp_U.const_mul (-(Real.sqrt s : ℂ)) using 1
    funext x
    simp [pairFactor]
  · have heq : pairFactor P s true true =
        fun x => ((Real.sqrt s : ℂ) ^ 2) * (P.U x * P.V x) := by
      funext x
      simp only [pairFactor, ite_true]
      ring
    rw [heq]
    exact P.memLp_UV.const_mul _

theorem pairFactor_gram_integrable (P : PairLaw) (s : ℝ)
    (upper lower upper' lower' : Bool) :
    Integrable (fun x => pairFactor P s upper lower x *
      conj (pairFactor P s upper' lower' x)) P.law :=
  complex_gram_integrable (pairFactor_memLp P s upper lower)
    (pairFactor_memLp P s upper' lower')

theorem pairFactor_both (P : PairLaw) {s : ℝ} (hs : 0 ≤ s) (x : Coordinates P.dim) :
    pairFactor P s true true x = (s : ℂ) * (P.U x * P.V x) := by
  have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
    exact_mod_cast Real.sq_sqrt hs
  unfold pairFactor
  simp only [ite_true]
  calc
    _ = (Real.sqrt s : ℂ) ^ 2 * (P.U x * P.V x) := by ring
    _ = _ := by rw [hsq]

/-- The mean of one pair factor. Single selected directions vanish by centering;
a selected transposition contributes the mean product `s tau`. -/
theorem pairFactor_integral (P : PairLaw) {s : ℝ} (hs : 0 ≤ s)
    (upper lower : Bool) :
    (∫ x, pairFactor P s upper lower x ∂P.law) =
      if upper then (if lower then (s : ℂ) * P.tau else 0)
      else (if lower then 0 else 1) := by
  cases upper <;> cases lower
  · simp [pairFactor]
  · simp only [pairFactor, Bool.false_eq_true, ite_false, ite_true, one_mul]
    rw [integral_const_mul, P.centered_V]
    simp
  · simp only [pairFactor, Bool.false_eq_true, ite_false, ite_true, mul_one]
    rw [integral_const_mul, P.centered_U]
    simp
  · simp_rw [pairFactor_both P hs]
    rw [integral_const_mul]
    rfl

def diagonalFactor (D : DiagonalLaw) (s : ℝ) (z : ℂ)
    (active : Bool) (x : Coordinates D.dim) : ℂ :=
  if active then z - (Real.sqrt s : ℂ) * D.label x else 1

theorem diagonalFactor_memLp (D : DiagonalLaw) (s : ℝ) (z : ℂ) (active : Bool) :
    MemLp (diagonalFactor D s z active) 2 D.law := by
  cases active
  · exact memLp_const _
  · convert (memLp_const z).sub (D.memLp_label.const_mul (Real.sqrt s : ℂ)) using 1
    funext x
    simp [diagonalFactor]

theorem diagonalFactor_gram_integrable (D : DiagonalLaw) (s : ℝ) (z : ℂ)
    (active active' : Bool) :
    Integrable (fun x => diagonalFactor D s z active x *
      conj (diagonalFactor D s z active' x)) D.law :=
  complex_gram_integrable (diagonalFactor_memLp D s z active)
    (diagonalFactor_memLp D s z active')

theorem diagonalFactor_integral (D : DiagonalLaw) (s : ℝ) (z : ℂ) (active : Bool) :
    (∫ x, diagonalFactor D s z active x ∂D.law) = if active then z else 1 := by
  cases active
  · change (∫ _ : Coordinates D.dim, (1 : ℂ) ∂D.law) = 1
    simp
  · change (∫ x, z - (Real.sqrt s : ℂ) * D.label x ∂D.law) = z
    rw [integral_sub (integrable_const _) (D.integrable_label.const_mul _),
      integral_const_mul, D.centered]
    simp

end EllipticLaw
