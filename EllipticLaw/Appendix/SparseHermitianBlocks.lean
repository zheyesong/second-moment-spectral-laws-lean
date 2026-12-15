module

public import EllipticLaw.Appendix.Hermitization
public import Mathlib.Data.Matrix.Basis
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Sparse independent blocks in the Hermitization -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixFrobeniusSq_single (i j : ι) (c : ℂ) :
    matrixFrobeniusSq (Matrix.single i j c) = ‖c‖^2 := by
  simp only [matrixFrobeniusSq,Matrix.single_apply]
  simp_rw [apply_ite norm,apply_ite (fun r : ℝ => r^2)]
  simp [ite_and]

theorem matrix_single_norm_le (i j : ι) (c : ℂ) : ‖Matrix.single i j c‖ ≤ ‖c‖ := by
  have hh := matrix_operator_norm_square_le_frobenius (Matrix.single i j c)
  rw [matrixFrobeniusSq_single] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem hermitized_single_norm_le (i j : ι) (c : ℂ) :
    ‖hermitization (Matrix.single i j c)‖ ≤ 2*‖c‖ := by
  have hh := matrix_operator_norm_square_le_frobenius (hermitization (Matrix.single i j c))
  rw [hermitization_frobeniusSq,matrixFrobeniusSq_single] at hh
  have h0 := norm_nonneg (hermitization (Matrix.single i j c))
  have hc := norm_nonneg c
  nlinarith

def hermitianPairAtom (i j : ι) (u v : ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  hermitization (Matrix.single i j u+Matrix.single j i v)

theorem hermitianPairAtom_isHermitian (i j : ι) (u v : ℂ) :
    (hermitianPairAtom i j u v).IsHermitian := hermitization_isHermitian _

theorem hermitianPairAtom_expansion (i j : ι) (u v : ℂ) :
    hermitianPairAtom i j u v =
      Matrix.single (Sum.inl i) (Sum.inr j) u+
      Matrix.single (Sum.inl j) (Sum.inr i) v+
      Matrix.single (Sum.inr j) (Sum.inl i) (conj u)+
      Matrix.single (Sum.inr i) (Sum.inl j) (conj v) := by
  ext a b
  cases a <;> cases b <;>
    simp [hermitianPairAtom,hermitization,Matrix.single_apply,Matrix.conjTranspose_apply,
      and_comm,map_add]

theorem hermitianPairAtom_norm_le (i j : ι) (u v : ℂ) :
    ‖hermitianPairAtom i j u v‖ ≤ 2*(‖u‖+‖v‖) := by
  have he : hermitianPairAtom i j u v =
      hermitization (Matrix.single i j u)+hermitization (Matrix.single j i v) :=
    hermitizationLinear.map_add _ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    (hermitized_single_norm_le i j u) (hermitized_single_norm_le j i v)).trans_eq (by ring))

theorem matrix_single_sandwich_apply (R T : Matrix ι ι ℂ) (i j a b : ι) (c : ℂ) :
    (R*Matrix.single i j c*T) a b = R a i*c*T j b := by
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and]

theorem integral_matrix_single {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (i j : ι) {f : Ω → ℂ} (hf : Integrable f μ) :
    (∫ x, Matrix.single i j (f x) ∂μ) = Matrix.single i j (∫ x, f x ∂μ) := by
  let L : ℂ →L[ℂ] Matrix ι ι ℂ := (Matrix.singleLinearMap ℂ i j).toContinuousLinearMap
  exact L.integral_comp_comm hf

theorem integral_smul_hermitianPairAtom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (i j : ι) (a u v : Ω → ℂ)
    (hau : Integrable (fun x => a x*u x) μ) (hav : Integrable (fun x => a x*v x) μ)
    (hacu : Integrable (fun x => a x*conj (u x)) μ)
    (hacv : Integrable (fun x => a x*conj (v x)) μ) :
    (∫ x, a x • hermitianPairAtom i j (u x) (v x) ∂μ) =
      Matrix.single (Sum.inl i) (Sum.inr j) (∫ x, a x*u x ∂μ)+
      Matrix.single (Sum.inl j) (Sum.inr i) (∫ x, a x*v x ∂μ)+
      Matrix.single (Sum.inr j) (Sum.inl i) (∫ x, a x*conj (u x) ∂μ)+
      Matrix.single (Sum.inr i) (Sum.inl j) (∫ x, a x*conj (v x) ∂μ) := by
  have hi (p q : ι ⊕ ι) {f : Ω → ℂ} (hf : Integrable f μ) :
      Integrable (fun x => Matrix.single p q (f x)) μ :=
    ((Matrix.singleLinearMap ℂ p q : ℂ →ₗ[ℂ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ).toContinuousLinearMap).integrable_comp hf
  simp_rw [hermitianPairAtom_expansion,smul_add,Matrix.smul_single,smul_eq_mul]
  have h1 := integral_add (hi (Sum.inl i) (Sum.inr j) hau)
    (hi (Sum.inl j) (Sum.inr i) hav)
  have h2 := integral_add ((hi (Sum.inl i) (Sum.inr j) hau).add
    (hi (Sum.inl j) (Sum.inr i) hav)) (hi (Sum.inr j) (Sum.inl i) hacu)
  have h3 := integral_add (((hi (Sum.inl i) (Sum.inr j) hau).add
    (hi (Sum.inl j) (Sum.inr i) hav)).add (hi (Sum.inr j) (Sum.inl i) hacu))
    (hi (Sum.inr i) (Sum.inl j) hacv)
  dsimp only [Pi.add_apply] at h1 h2 h3
  rw [h3,h2,h1]
  simp only [integral_matrix_single μ _ _ hau,integral_matrix_single μ _ _ hav,
    integral_matrix_single μ _ _ hacu,integral_matrix_single μ _ _ hacv]

end EllipticLaw
