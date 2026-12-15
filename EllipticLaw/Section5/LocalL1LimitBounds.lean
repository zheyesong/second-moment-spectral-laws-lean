module

public import EllipticLaw.Section5.BoundedPointwiseLocalL1
public import EllipticLaw.Section4.FockBrownComparisons

/-! # Uniform local-distance bounds pass to both local L1 limits -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace EllipticLaw.Section5
open EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem planarLocalDistance_limit_le (f g : ℕ → ℂ → ℝ) (F G : ℂ → ℝ)
    (hf : ∀ n, PlanarLocallyIntegrable (f n)) (hg : ∀ n, PlanarLocallyIntegrable (g n))
    (hF : PlanarLocallyIntegrable F) (hG : PlanarLocallyIntegrable G)
    (hfl : TendstoPlanarLocalL1 f F) (hgl : TendstoPlanarLocalL1 g G)
    (R B : ℝ) (hBound : ∀ n, planarLocalDistance (f n) (g n) R ≤ B) :
    planarLocalDistance F G R ≤ B := by
  have hTri (n : ℕ) : planarLocalDistance F G R ≤
      planarLocalDistance (f n) F R + B + planarLocalDistance (g n) G R := by
    have h1 := planarLocalDistance_triangle R (hF R) (hf n R) (hG R)
    have h2 := planarLocalDistance_triangle R (hf n R) (hg n R) (hG R)
    rw [planarLocalDistance_symm F (f n)] at h1
    linarith [hBound n]
  have hLim := ((hfl R).add_const B).add (hgl R)
  simp only [zero_add, add_zero] at hLim
  exact ge_of_tendsto hLim (Eventually.of_forall hTri)

theorem planarLocalDistance_congr_ae_right (f g h : ℂ → ℝ)
    (hgh : g =ᵐ[(volume : Measure ℂ)] h) (R : ℝ) :
    planarLocalDistance f g R = planarLocalDistance f h R := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hgh] with z hz
  rw [hz]

theorem symmetric_regularization_brown_local_error {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : Profile ι)
    (hS : ∀ i j, 0 ≤ S i j) (hSym : ∀ i j, S i j = S j i)
    (a : ι → ℂ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    planarLocalDistance (fockRegularizedLogPotential S a η)
      (measureLogPotential (fockBrownMeasure S hS a)) R ≤
        η * ((volume.real (Metric.closedBall (0 : ℂ) R) + planarInverseExcessConstant) / 2) := by
  rw [← planarLocalDistance_congr_ae_right _ _ _
    (fockBrownMeasure_potential_ae S hS a) R]
  exact symmetric_regularization_closedDisk_error S hS hSym a R hη

end EllipticLaw.Section5
