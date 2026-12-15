module

public import EllipticLaw.Section4.PressureLogarithmicTails

/-! # Local L1 comparison and uniqueness in the plane -/

@[expose] public section
noncomputable section
open MeasureTheory Filter

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

def PlanarLocallyIntegrable (f : ℂ → ℝ) : Prop :=
  ∀ T : ℝ, IntegrableOn f (Metric.closedBall (0 : ℂ) T)

def planarLocalDistance (f g : ℂ → ℝ) (T : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) T, |f z - g z|

def TendstoPlanarLocalL1 (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ) : Prop :=
  ∀ T : ℝ, Tendsto (fun n => planarLocalDistance (f n) g T) atTop (nhds 0)

theorem planarLocalDistance_nonneg (f g : ℂ → ℝ) (T : ℝ) : 0 ≤ planarLocalDistance f g T :=
  integral_nonneg (fun z => abs_nonneg _)

theorem planarLocalDistance_symm (f g : ℂ → ℝ) (T : ℝ) :
    planarLocalDistance f g T = planarLocalDistance g f T := by
  unfold planarLocalDistance
  congr 1
  funext z
  exact abs_sub_comm _ _

theorem planarLocalDistance_triangle {f g h : ℂ → ℝ} (T : ℝ)
    (hf : IntegrableOn f (Metric.closedBall (0 : ℂ) T))
    (hg : IntegrableOn g (Metric.closedBall (0 : ℂ) T))
    (hh : IntegrableOn h (Metric.closedBall (0 : ℂ) T)) :
    planarLocalDistance f h T ≤ planarLocalDistance f g T + planarLocalDistance g h T := by
  have hi := integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
    (fun z => abs_sub_le (f z) (g z) (h z))
  have he := integral_add (hf.sub hg).abs (hg.sub hh).abs
  simp only [Pi.add_apply, Pi.sub_apply] at hi he
  exact hi.trans_eq he

theorem tendstoPlanarLocalL1_of_triangle (f g : ℕ → ℂ → ℝ) (h : ℂ → ℝ)
    (hf : ∀ n, PlanarLocallyIntegrable (f n)) (hg : ∀ n, PlanarLocallyIntegrable (g n))
    (hh : PlanarLocallyIntegrable h)
    (hfg : ∀ T, Tendsto (fun n => planarLocalDistance (f n) (g n) T) atTop (nhds 0))
    (hgh : TendstoPlanarLocalL1 g h) : TendstoPlanarLocalL1 f h := by
  intro T
  apply squeeze_zero (fun n => planarLocalDistance_nonneg _ _ _)
    (fun n => planarLocalDistance_triangle T (hf n T) (hg n T) (hh T))
  simpa only [add_zero] using! (hfg T).add (hgh T)

theorem ae_eq_of_planarLocalDistance_zero {f g : ℂ → ℝ}
    (hf : PlanarLocallyIntegrable f) (hg : PlanarLocallyIntegrable g)
    (hDist : ∀ n : ℕ, planarLocalDistance f g (n + 1 : ℝ) = 0) :
    f =ᵐ[(volume : Measure ℂ)] g := by
  have hCover : (⋃ n : ℕ, Metric.closedBall (0 : ℂ) (n + 1 : ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hBalls : ∀ n : ℕ, f =ᵐ[(volume : Measure ℂ).restrict (Metric.closedBall (0 : ℂ) (n + 1 : ℝ))] g := by
    intro n
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (fun z => abs_nonneg (f z - g z))) ((hf _).sub (hg _)).abs).mp (hDist n)
    filter_upwards [hz] with z hz
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  have hh := (ae_restrict_iUnion_iff (μ := (volume : Measure ℂ))
    (fun n : ℕ => Metric.closedBall (0 : ℂ) (n + 1 : ℝ)) (fun z => f z = g z)).mpr hBalls
  simpa only [hCover, Measure.restrict_univ] using! hh

theorem tendstoPlanarLocalL1_unique (f : ℕ → ℂ → ℝ) (g h : ℂ → ℝ)
    (hf : ∀ n, PlanarLocallyIntegrable (f n)) (hg : PlanarLocallyIntegrable g)
    (hh : PlanarLocallyIntegrable h) (hfg : TendstoPlanarLocalL1 f g) (hfh : TendstoPlanarLocalL1 f h) :
    g =ᵐ[(volume : Measure ℂ)] h := by
  apply ae_eq_of_planarLocalDistance_zero hg hh
  intro k
  have hB : ∀ n, planarLocalDistance g h (k + 1 : ℝ) ≤
      planarLocalDistance (f n) g (k + 1 : ℝ) + planarLocalDistance (f n) h (k + 1 : ℝ) := by
    intro n
    have hb := planarLocalDistance_triangle (k + 1 : ℝ) (hg _) (hf n _) (hh _)
    rwa [planarLocalDistance_symm g (f n)] at hb
  have hLe : planarLocalDistance g h (k + 1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto (by simpa only [add_zero] using! (hfg (k + 1 : ℝ)).add (hfh (k + 1 : ℝ)))
    exact Eventually.of_forall hB
  exact le_antisymm hLe (planarLocalDistance_nonneg _ _ _)

end EllipticLaw.Section4
