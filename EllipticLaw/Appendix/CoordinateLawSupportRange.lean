module

public import EllipticLaw.Appendix.LinearCoordinateLaw
public import EllipticLaw.Appendix.RealSubspaceDiagonalLaw

/-! # Recover the actual real support of a coordinate law

Every faithful coordinate law gives a law on the real range of its ambient
labels. The converse input model is therefore inhabited, and neither model
imposes extra support assumptions.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def PairLaw.ambientEmbedding (P : PairLaw) : Coordinates P.dim →ₗ[ℝ] ComplexPairSpace where
  toFun x := WithLp.toLp 2 ![P.U x,P.V x]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply,map_add]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply,map_smul,smul_eq_mul]

theorem PairLaw.ambientEmbedding_zero (P : PairLaw) (x : Coordinates P.dim) :
    P.ambientEmbedding x 0=P.U x := rfl

theorem PairLaw.ambientEmbedding_one (P : PairLaw) (x : Coordinates P.dim) :
    P.ambientEmbedding x 1=P.V x := rfl

theorem PairLaw.ambientEmbedding_injective (P : PairLaw) : Function.Injective P.ambientEmbedding := by
  intro x y h
  apply P.faithful
  apply Prod.ext
  · exact congrArg (fun v : ComplexPairSpace => v 0) h
  · exact congrArg (fun v : ComplexPairSpace => v 1) h

def PairLaw.ambientSupport (P : PairLaw) : Submodule ℝ ComplexPairSpace := P.ambientEmbedding.range

def PairLaw.ambientSupportEquiv (P : PairLaw) : Coordinates P.dim ≃ₗ[ℝ] P.ambientSupport :=
  LinearEquiv.ofInjective P.ambientEmbedding P.ambientEmbedding_injective

theorem PairLaw.ambientSupportEquiv_U (P : PairLaw) (x : Coordinates P.dim) :
    realSubspacePairProjection P.ambientSupport 0 (P.ambientSupportEquiv x)=P.U x := rfl

theorem PairLaw.ambientSupportEquiv_V (P : PairLaw) (x : Coordinates P.dim) :
    realSubspacePairProjection P.ambientSupport 1 (P.ambientSupportEquiv x)=P.V x := rfl

def PairLaw.toRealSubspaceLaw (P : PairLaw) : RealSubspacePairLaw where
  support := P.ambientSupport
  law := P.law.map P.ambientSupportEquiv
  probability := (Measure.isProbabilityMeasure_map_iff
    (linearCoordinate_measurable P.ambientSupportEquiv).aemeasurable).mpr inferInstance
  bounded_density := linearCoordinate_map_bounded_density P.ambientSupportEquiv P.law P.bounded_density
  U_memLp := by
    apply (linearCoordinate_memLp_map_iff P.ambientSupportEquiv P.law _ 2).mpr
    simpa only [PairLaw.ambientSupportEquiv_U] using! P.memLp_U
  V_memLp := by
    apply (linearCoordinate_memLp_map_iff P.ambientSupportEquiv P.law _ 2).mpr
    simpa only [PairLaw.ambientSupportEquiv_V] using! P.memLp_V
  product_memLp := by
    apply (linearCoordinate_memLp_map_iff P.ambientSupportEquiv P.law _ 2).mpr
    simpa only [PairLaw.ambientSupportEquiv_U,PairLaw.ambientSupportEquiv_V] using! P.memLp_UV
  centered_U := by
    rw [linearCoordinate_integral_map]
    simpa only [PairLaw.ambientSupportEquiv_U] using! P.centered_U
  centered_V := by
    rw [linearCoordinate_integral_map]
    simpa only [PairLaw.ambientSupportEquiv_V] using! P.centered_V
  variance_U := by
    rw [linearCoordinate_integral_map]
    simpa only [PairLaw.ambientSupportEquiv_U] using! P.variance_U
  variance_V := by
    rw [linearCoordinate_integral_map]
    simpa only [PairLaw.ambientSupportEquiv_V] using! P.variance_V
  tau_lt_one := by
    rw [linearCoordinate_integral_map]
    simpa only [PairLaw.ambientSupportEquiv_U,PairLaw.ambientSupportEquiv_V] using! P.tau_lt_one
  kappa_lt_one := by
    rw [linearCoordinate_integral_map]
    simpa only [PairLaw.ambientSupportEquiv_U,PairLaw.ambientSupportEquiv_V] using! P.kappa_lt_one

theorem PairLaw.toRealSubspaceLaw_tau (P : PairLaw) : P.toRealSubspaceLaw.tau=P.tau := by
  change (∫ x : P.ambientSupport, realSubspacePairProjection P.ambientSupport 0 x*
    realSubspacePairProjection P.ambientSupport 1 x ∂P.law.map P.ambientSupportEquiv)=P.tau
  rw [linearCoordinate_integral_map]
  rfl

theorem PairLaw.toRealSubspaceLaw_kappa (P : PairLaw) : P.toRealSubspaceLaw.kappa=P.kappa := by
  change (∫ x : P.ambientSupport, realSubspacePairProjection P.ambientSupport 0 x*
    conj (realSubspacePairProjection P.ambientSupport 1 x) ∂P.law.map P.ambientSupportEquiv)=P.kappa
  rw [linearCoordinate_integral_map]
  rfl

theorem PairLaw.ambientSupport_finrank (P : PairLaw) : Module.finrank ℝ P.ambientSupport=P.dim := by
  rw [← P.ambientSupportEquiv.finrank_eq]
  exact finrank_euclideanSpace_fin

theorem PairLaw.ambientSupportEquiv_measurePreserving (P : PairLaw) :
    MeasurePreserving P.ambientSupportEquiv P.law P.toRealSubspaceLaw.law :=
  ⟨linearCoordinate_measurable P.ambientSupportEquiv,rfl⟩

def DiagonalLaw.ambientSupport (D : DiagonalLaw) : Submodule ℝ ℂ := D.label.range

def DiagonalLaw.ambientSupportEquiv (D : DiagonalLaw) : Coordinates D.dim ≃ₗ[ℝ] D.ambientSupport :=
  LinearEquiv.ofInjective D.label D.faithful

theorem DiagonalLaw.ambientSupportEquiv_label (D : DiagonalLaw) (x : Coordinates D.dim) :
    (D.ambientSupportEquiv x:ℂ)=D.label x := rfl

def DiagonalLaw.toRealSubspaceLaw (D : DiagonalLaw) : RealSubspaceDiagonalLaw where
  support := D.ambientSupport
  law := D.law.map D.ambientSupportEquiv
  probability := (Measure.isProbabilityMeasure_map_iff
    (linearCoordinate_measurable D.ambientSupportEquiv).aemeasurable).mpr inferInstance
  bounded_density := linearCoordinate_map_bounded_density D.ambientSupportEquiv D.law D.bounded_density
  label_memLp := by
    apply (linearCoordinate_memLp_map_iff D.ambientSupportEquiv D.law _ 2).mpr
    simpa only [DiagonalLaw.ambientSupportEquiv_label] using! D.memLp_label
  centered := by
    rw [linearCoordinate_integral_map]
    simpa only [DiagonalLaw.ambientSupportEquiv_label] using! D.centered
  variance := by
    rw [linearCoordinate_integral_map]
    simpa only [DiagonalLaw.ambientSupportEquiv_label] using! D.variance

theorem DiagonalLaw.ambientSupport_finrank (D : DiagonalLaw) : Module.finrank ℝ D.ambientSupport=D.dim := by
  rw [← D.ambientSupportEquiv.finrank_eq]
  exact finrank_euclideanSpace_fin

theorem DiagonalLaw.ambientSupportEquiv_measurePreserving (D : DiagonalLaw) :
    MeasurePreserving D.ambientSupportEquiv D.law D.toRealSubspaceLaw.law :=
  ⟨linearCoordinate_measurable D.ambientSupportEquiv,rfl⟩

end EllipticLaw
