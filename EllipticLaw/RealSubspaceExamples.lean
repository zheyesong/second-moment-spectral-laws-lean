module

public import EllipticLaw.Appendix.SupportRangeSampling
public import EllipticLaw.Appendix.RealGaussianLaws
public import EllipticLaw.Section3RealSubspaces

/-! # Concrete witnesses for laws on proper real support subspaces -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.Elementwise

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def realGaussianSubspacePairLaw (ρ : ℝ) (hρ : |ρ| < 1) : RealSubspacePairLaw :=
  (realGaussianPairLaw ρ hρ).toRealSubspaceLaw

def realGaussianSubspaceDiagonalLaw : RealSubspaceDiagonalLaw := realGaussianDiagonalLaw.toRealSubspaceLaw

theorem realGaussianSubspacePairLaw_tau (ρ : ℝ) (hρ : |ρ| < 1) :
    (realGaussianSubspacePairLaw ρ hρ).tau=(ρ:ℂ) := by
  rw [realGaussianSubspacePairLaw,PairLaw.toRealSubspaceLaw_tau,realGaussianPairLaw_tau]

theorem realGaussianSubspacePairLaw_kappa (ρ : ℝ) (hρ : |ρ| < 1) :
    (realGaussianSubspacePairLaw ρ hρ).kappa=(ρ:ℂ) := by
  rw [realGaussianSubspacePairLaw,PairLaw.toRealSubspaceLaw_kappa,realGaussianPairLaw_kappa]

theorem realGaussianSubspacePairLaw_support_dimension (ρ : ℝ) (hρ : |ρ| < 1) :
    Module.finrank ℝ (realGaussianSubspacePairLaw ρ hρ).support=2 :=
  (realGaussianPairLaw ρ hρ).ambientSupport_finrank

theorem realGaussianSubspaceDiagonalLaw_support_dimension :
    Module.finrank ℝ realGaussianSubspaceDiagonalLaw.support=1 :=
  realGaussianDiagonalLaw.ambientSupport_finrank

instance realSubspacePairLaw_nonempty : Nonempty RealSubspacePairLaw :=
  ⟨realGaussianSubspacePairLaw 0 (by norm_num)⟩

instance realSubspaceDiagonalLaw_nonempty : Nonempty RealSubspaceDiagonalLaw :=
  ⟨realGaussianSubspaceDiagonalLaw⟩

theorem realGaussianSubspace_mean_boundedLipschitz_ellipticLaw
    (ρ : ℝ) (hρ : |ρ| < 1) (S : ProfileSequence) :
    Tendsto (fun n => ∫ ω,
      boundedLipschitzDist (empiricalEigenvalueMeasure (realSubspaceReciprocalMatrix
        (realGaussianSubspacePairLaw ρ hρ) realGaussianSubspaceDiagonalLaw (S.S n) ω))
          (ellipticMeasure (ρ:ℂ))
        ∂realSubspaceSampleMeasure (realGaussianSubspacePairLaw ρ hρ) realGaussianSubspaceDiagonalLaw (n+1))
      atTop (nhds 0) := by
  simpa only [realGaussianSubspacePairLaw_tau] using
    canonical_mean_boundedLipschitz_ellipticLaw_realSubspaces
      (realGaussianSubspacePairLaw ρ hρ) realGaussianSubspaceDiagonalLaw S

end EllipticLaw
