module

public import EllipticLaw.Appendix.Hermitization

/-! # Exact diagonal and off-diagonal trace structure of Hermitization -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedGram_inverse_trace_real (A : Matrix ι ι ℂ) (η : ℝ) :
    ((regularizedGram A η)⁻¹).trace.im = 0 := by
  have hB : ((regularizedGram A η)⁻¹).IsHermitian := (regularizedGram_isHermitian A η).inv
  have he := congrArg Matrix.trace hB.eq
  rw [Matrix.trace_conjTranspose] at he
  have hh := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hh
  linarith

theorem regularizedGram_inverse_trace_flip (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    ((regularizedGram Aᴴ η)⁻¹).trace = ((regularizedGram A η)⁻¹).trace := by
  let B := (regularizedGram A η)⁻¹
  let C := (regularizedGram Aᴴ η)⁻¹
  have hB : B*regularizedGram A η = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (regularizedGram_norm_det_pos A hη).ne'))
  have hC : C*regularizedGram Aᴴ η = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (regularizedGram_norm_det_pos Aᴴ hη).ne'))
  have hCA : C*A = A*B := regularizedGram_inverse_intertwine A hη
  have h11 : A*B*Aᴴ+(η^2:ℂ) • C = 1 := by
    simpa only [regularizedGram,Matrix.conjTranspose_conjTranspose,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,hCA] using hC
  have h22 : B*Aᴴ*A+(η^2:ℂ) • B = 1 := by
    simpa only [regularizedGram,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      ← Matrix.mul_assoc] using hB
  have hc := congrArg Matrix.trace h11
  have hb := congrArg Matrix.trace h22
  simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at hc hb
  have hcyc : (A*B*Aᴴ).trace = (B*Aᴴ*A).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  rw [hcyc] at hc
  have he : (η^2:ℂ)*(C.trace-B.trace) = 0 := by linear_combination hc-hb
  have hn : (η^2:ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hη).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

def hermitizedDiagonalMean (A : Matrix ι ι ℂ) (ξ : ℂ) (upper : Bool) : ℂ :=
  (∑ i, hermitianResolvent (hermitization A) ξ
    (if upper then Sum.inl i else Sum.inr i) (if upper then Sum.inl i else Sum.inr i)) /
    (Fintype.card ι:ℂ)

def hermitizedOffDiagonalMean (A : Matrix ι ι ℂ) (ξ : ℂ) : ℂ :=
  (∑ i, hermitianResolvent (hermitization A) ξ (Sum.inl i) (Sum.inr i)) /(Fintype.card ι:ℂ)

theorem hermitizedDiagonalMean_height [Nonempty ι] (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) (upper : Bool) :
    hermitizedDiagonalMean A ((η:ℂ)*Complex.I) upper = (regularizedHeightTrace A η:ℂ)*Complex.I := by
  have hN : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hTr : (((regularizedGram A η)⁻¹).trace.re:ℂ) = ((regularizedGram A η)⁻¹).trace := by
    apply Complex.ext
    · simp
    · simpa using (regularizedGram_inverse_trace_real A η).symm
  unfold hermitizedDiagonalMean
  rw [hermitization_resolvent_blocks A hη]
  cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,
    ← Finset.mul_sum]
  · change ((η:ℂ)*Complex.I)*((regularizedGram A η)⁻¹).trace/(Fintype.card ι:ℂ) = _
    rw [← hTr]
    simp only [regularizedHeightTrace,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  · change ((η:ℂ)*Complex.I)*((regularizedGram Aᴴ η)⁻¹).trace/(Fintype.card ι:ℂ) = _
    rw [regularizedGram_inverse_trace_flip A hη,← hTr]
    simp only [regularizedHeightTrace,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    ring

theorem hermitizedOffDiagonalMean_height (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    hermitizedOffDiagonalMean A ((η:ℂ)*Complex.I) =
      (A*(regularizedGram A η)⁻¹).trace/(Fintype.card ι:ℂ) := by
  simp only [hermitizedOffDiagonalMean,hermitization_resolvent_blocks A hη,Matrix.fromBlocks_apply₁₂,
    Matrix.trace,Matrix.diag]

theorem hermitized_lowerOffDiagonalMean_height (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    (∑ i, hermitianResolvent (hermitization A) ((η:ℂ)*Complex.I) (Sum.inr i) (Sum.inl i)) /
      (Fintype.card ι:ℂ) = conj (hermitizedOffDiagonalMean A ((η:ℂ)*Complex.I)) := by
  have hB : ((regularizedGram A η)⁻¹).IsHermitian := (regularizedGram_isHermitian A η).inv
  rw [hermitizedOffDiagonalMean_height A hη,hermitization_resolvent_blocks A hη]
  simp only [Matrix.fromBlocks_apply₂₁,map_div₀,Complex.conj_natCast]
  congr 1
  change ((regularizedGram A η)⁻¹*Aᴴ).trace = conj ((A*(regularizedGram A η)⁻¹).trace)
  simpa only [Matrix.conjTranspose_mul,hB.eq,Complex.star_def] using
    (Matrix.trace_conjTranspose (A*(regularizedGram A η)⁻¹))

end EllipticLaw
