module

public import EllipticLaw.Appendix.OrthonormalCoordinateLaw
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Pair-law inputs directly on real subspaces of complex two-space

The input consists only of the paper's support, density and ambient moment
conditions. Orthonormal coordinates give the concrete `PairLaw` used by the
formalization. Positive support dimension follows from unit variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev ComplexPairSpace := EuclideanSpace ℂ (Fin 2)

instance complexPairSpace_realInnerProductSpace : InnerProductSpace ℝ ComplexPairSpace :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : Fin 2 => ℂ)

def realSubspacePairProjection (L : Submodule ℝ ComplexPairSpace) (i : Fin 2) : L →ₗ[ℝ] ℂ :=
  (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℂ) i).comp L.subtype

theorem realSubspacePairProjection_apply (L : Submodule ℝ ComplexPairSpace) (i : Fin 2) (x : L) :
    realSubspacePairProjection L i x=(x:ComplexPairSpace) i := rfl

structure RealSubspacePairLaw where
  support : Submodule ℝ ComplexPairSpace
  law : Measure support
  probability : IsProbabilityMeasure law
  bounded_density : ∃ C : ℝ≥0, law ≤ (C:ℝ≥0∞) • volume
  U_memLp : MemLp (realSubspacePairProjection support 0) 2 law
  V_memLp : MemLp (realSubspacePairProjection support 1) 2 law
  product_memLp : MemLp (fun x => realSubspacePairProjection support 0 x*
    realSubspacePairProjection support 1 x) 2 law
  centered_U : (∫ x, realSubspacePairProjection support 0 x ∂law)=0
  centered_V : (∫ x, realSubspacePairProjection support 1 x ∂law)=0
  variance_U : (∫ x, ‖realSubspacePairProjection support 0 x‖^2 ∂law)=1
  variance_V : (∫ x, ‖realSubspacePairProjection support 1 x‖^2 ∂law)=1
  tau_lt_one : ‖∫ x, realSubspacePairProjection support 0 x*
    realSubspacePairProjection support 1 x ∂law‖ < 1
  kappa_lt_one : ‖∫ x, realSubspacePairProjection support 0 x*
    conj (realSubspacePairProjection support 1 x) ∂law‖ < 1

attribute [instance] RealSubspacePairLaw.probability

def RealSubspacePairLaw.tau (P : RealSubspacePairLaw) : ℂ :=
  ∫ x, realSubspacePairProjection P.support 0 x*realSubspacePairProjection P.support 1 x ∂P.law

def RealSubspacePairLaw.kappa (P : RealSubspacePairLaw) : ℂ :=
  ∫ x, realSubspacePairProjection P.support 0 x*conj (realSubspacePairProjection P.support 1 x) ∂P.law

theorem RealSubspacePairLaw.dim_pos (P : RealSubspacePairLaw) :
    0 < Module.finrank ℝ P.support := by
  rcases subsingleton_or_nontrivial P.support with h | h
  · letI := h
    have hz : ∀ x : P.support, realSubspacePairProjection P.support 0 x=0 := by
      intro x
      rw [Subsingleton.elim x 0,map_zero]
    have hh := P.variance_U
    simp only [hz,norm_zero,zero_pow two_ne_zero,integral_zero] at hh
    norm_num at hh
  · letI := h
    exact Module.finrank_pos

theorem realSubspacePair_dim_le_four (L : Submodule ℝ ComplexPairSpace) :
    Module.finrank ℝ L ≤ 4 := by
  have hh := L.finrank_le
  have he : Module.finrank ℝ ComplexPairSpace=4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ComplexPairSpace,Complex.finrank_real_complex]
    norm_num [ComplexPairSpace]
  rwa [he] at hh

def RealSubspacePairLaw.toPairLaw (P : RealSubspacePairLaw) : PairLaw where
  dim := Module.finrank ℝ P.support
  dim_pos := P.dim_pos
  dim_le_four := realSubspacePair_dim_le_four P.support
  law := orthonormalCoordinateLaw P.support P.law
  probability := inferInstance
  U := (realSubspacePairProjection P.support 0).comp (orthonormalCoordinates P.support).symm.toLinearMap
  V := (realSubspacePairProjection P.support 1).comp (orthonormalCoordinates P.support).symm.toLinearMap
  faithful := by
    intro x y h
    apply (orthonormalCoordinates P.support).symm.injective
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  bounded_density := orthonormalCoordinateLaw_bounded_density P.support P.law P.bounded_density
  integrable_U := orthonormalCoordinateLaw_integrable P.support P.law (P.U_memLp.integrable (by norm_num))
  integrable_V := orthonormalCoordinateLaw_integrable P.support P.law (P.V_memLp.integrable (by norm_num))
  centered_U := (orthonormalCoordinateLaw_integral P.support P.law
    (P.U_memLp.integrable (by norm_num)).aestronglyMeasurable).trans P.centered_U
  centered_V := (orthonormalCoordinateLaw_integral P.support P.law
    (P.V_memLp.integrable (by norm_num)).aestronglyMeasurable).trans P.centered_V
  square_integrable_U := orthonormalCoordinateLaw_integrable P.support P.law
    (memLp_norm_square_integrable P.U_memLp)
  square_integrable_V := orthonormalCoordinateLaw_integrable P.support P.law
    (memLp_norm_square_integrable P.V_memLp)
  variance_U := (orthonormalCoordinateLaw_integral P.support P.law
    (memLp_norm_square_integrable P.U_memLp).aestronglyMeasurable).trans P.variance_U
  variance_V := (orthonormalCoordinateLaw_integral P.support P.law
    (memLp_norm_square_integrable P.V_memLp).aestronglyMeasurable).trans P.variance_V
  mixed_integrable := orthonormalCoordinateLaw_integrable P.support P.law
    (memLp_norm_square_integrable P.product_memLp)
  tau_lt_one := by
    have hh := orthonormalCoordinateLaw_integral P.support P.law
      (P.product_memLp.integrable (by norm_num)).aestronglyMeasurable
    simpa only [LinearMap.comp_apply] using! (congrArg norm hh).trans_lt P.tau_lt_one
  kappa_lt_one := by
    have hi := complex_gram_integrable P.U_memLp P.V_memLp
    have hh := orthonormalCoordinateLaw_integral P.support P.law hi.aestronglyMeasurable
    simpa only [LinearMap.comp_apply] using! (congrArg norm hh).trans_lt P.kappa_lt_one

theorem RealSubspacePairLaw.toPairLaw_tau (P : RealSubspacePairLaw) : P.toPairLaw.tau=P.tau := by
  simpa only [PairLaw.tau,RealSubspacePairLaw.tau,LinearMap.comp_apply] using!
    orthonormalCoordinateLaw_integral P.support P.law
      (P.product_memLp.integrable (by norm_num)).aestronglyMeasurable

theorem RealSubspacePairLaw.toPairLaw_kappa (P : RealSubspacePairLaw) : P.toPairLaw.kappa=P.kappa := by
  simpa only [PairLaw.kappa,RealSubspacePairLaw.kappa,LinearMap.comp_apply] using!
    orthonormalCoordinateLaw_integral P.support P.law
      (complex_gram_integrable P.U_memLp P.V_memLp).aestronglyMeasurable

theorem RealSubspacePairLaw.toPairLaw_U_coordinates (P : RealSubspacePairLaw) (x : P.support) :
    P.toPairLaw.U (orthonormalCoordinates P.support x)=(x:ComplexPairSpace) 0 := by
  change realSubspacePairProjection P.support 0
    ((orthonormalCoordinates P.support).symm (orthonormalCoordinates P.support x))= _
  rw [(orthonormalCoordinates P.support).symm_apply_apply]
  rfl

theorem RealSubspacePairLaw.toPairLaw_V_coordinates (P : RealSubspacePairLaw) (x : P.support) :
    P.toPairLaw.V (orthonormalCoordinates P.support x)=(x:ComplexPairSpace) 1 := by
  change realSubspacePairProjection P.support 1
    ((orthonormalCoordinates P.support).symm (orthonormalCoordinates P.support x))= _
  rw [(orthonormalCoordinates P.support).symm_apply_apply]
  rfl

end EllipticLaw
