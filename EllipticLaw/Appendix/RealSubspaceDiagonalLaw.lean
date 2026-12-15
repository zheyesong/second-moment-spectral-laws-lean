module

public import EllipticLaw.Appendix.RealSubspacePairLaw

/-! # Diagonal-law inputs directly on real subspaces of the complex plane -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

structure RealSubspaceDiagonalLaw where
  support : Submodule ℝ ℂ
  law : Measure support
  probability : IsProbabilityMeasure law
  bounded_density : ∃ C : ℝ≥0, law ≤ (C:ℝ≥0∞) • volume
  label_memLp : MemLp (fun x : support => (x:ℂ)) 2 law
  centered : (∫ x : support, (x:ℂ) ∂law)=0
  variance : (∫ x : support, ‖(x:ℂ)‖^2 ∂law)=1

attribute [instance] RealSubspaceDiagonalLaw.probability

theorem RealSubspaceDiagonalLaw.dim_pos (D : RealSubspaceDiagonalLaw) :
    0 < Module.finrank ℝ D.support := by
  rcases subsingleton_or_nontrivial D.support with h | h
  · letI := h
    have hz : ∀ x : D.support, (x:ℂ)=0 := by
      intro x
      rw [Subsingleton.elim x 0]
      rfl
    have hh := D.variance
    simp only [hz,norm_zero,zero_pow two_ne_zero,integral_zero] at hh
    norm_num at hh
  · letI := h
    exact Module.finrank_pos

theorem realSubspaceDiagonal_dim_le_two (L : Submodule ℝ ℂ) : Module.finrank ℝ L ≤ 2 := by
  simpa only [Complex.finrank_real_complex] using L.finrank_le

def RealSubspaceDiagonalLaw.toDiagonalLaw (D : RealSubspaceDiagonalLaw) : DiagonalLaw where
  dim := Module.finrank ℝ D.support
  dim_pos := D.dim_pos
  dim_le_two := realSubspaceDiagonal_dim_le_two D.support
  law := orthonormalCoordinateLaw D.support D.law
  probability := inferInstance
  label := D.support.subtype.comp (orthonormalCoordinates D.support).symm.toLinearMap
  faithful := by
    intro x y h
    apply (orthonormalCoordinates D.support).symm.injective
    exact Subtype.ext h
  bounded_density := orthonormalCoordinateLaw_bounded_density D.support D.law D.bounded_density
  integrable_label := orthonormalCoordinateLaw_integrable D.support D.law
    (D.label_memLp.integrable (by norm_num))
  centered := (orthonormalCoordinateLaw_integral D.support D.law
    (D.label_memLp.integrable (by norm_num)).aestronglyMeasurable).trans D.centered
  square_integrable := orthonormalCoordinateLaw_integrable D.support D.law
    (memLp_norm_square_integrable D.label_memLp)
  variance := (orthonormalCoordinateLaw_integral D.support D.law
    (memLp_norm_square_integrable D.label_memLp).aestronglyMeasurable).trans D.variance

theorem RealSubspaceDiagonalLaw.toDiagonalLaw_label_coordinates
    (D : RealSubspaceDiagonalLaw) (x : D.support) :
    D.toDiagonalLaw.label (orthonormalCoordinates D.support x)=(x:ℂ) := by
  change (((orthonormalCoordinates D.support).symm (orthonormalCoordinates D.support x)):ℂ)= _
  rw [(orthonormalCoordinates D.support).symm_apply_apply]

end EllipticLaw
