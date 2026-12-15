module

public import EllipticLaw.Appendix.EllipticDysonObjective

/-! # Continuity of the scalar Dyson solution in positive height -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem ellipticDysonScalar_height_continuous (ρ : ℝ) (z : ℂ) (r : ℝ) :
    Continuous (fun η => ellipticDysonScalar ρ z η r) := by
  unfold ellipticDysonScalar
  fun_prop

theorem ellipticDysonParameter_continuousAt {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) : ContinuousAt (ellipticDysonParameter ρ z) η := by
  have hq := ellipticDysonParameter_spec hρ hρ1 hη z
  change Tendsto (ellipticDysonParameter ρ z) (nhds η) (nhds (ellipticDysonParameter ρ z η))
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s,hslow,hsq⟩ := exists_between (show max 0 a < ellipticDysonParameter ρ z η from
      max_lt hq.1.1 ha)
    have hs0 : 0 < s := (le_max_left 0 a).trans_lt hslow
    have hsa : a < s := (le_max_right 0 a).trans_lt hslow
    have hs1 : s < 1 := hsq.trans hq.1.2
    have hF : ellipticDysonScalar ρ z η s < 1 := by
      have hh := ellipticDysonScalar_strictMonoOn hρ hρ1 hη z
        ⟨hs0.le,hs1⟩ ⟨hq.1.1.le,hq.1.2⟩ hsq
      rwa [hq.2] at hh
    have hnear := (ellipticDysonScalar_height_continuous ρ z s).continuousAt.eventually
      (gt_mem_nhds hF)
    filter_upwards [lt_mem_nhds hη,hnear] with t ht hFt
    have hr := ellipticDysonParameter_spec hρ hρ1 ht z
    have hslt : s < ellipticDysonParameter ρ z t := by
      by_contra hn
      have hh := (ellipticDysonScalar_strictMonoOn hρ hρ1 ht z).monotoneOn
        ⟨hr.1.1.le,hr.1.2⟩ ⟨hs0.le,hs1⟩ (le_of_not_gt hn)
      rw [hr.2] at hh
      linarith
    exact hsa.trans hslt
  · intro b hb
    obtain ⟨s,hqs,hshigh⟩ := exists_between (show ellipticDysonParameter ρ z η < min 1 b from
      lt_min hq.1.2 hb)
    have hs0 : 0 < s := hq.1.1.trans hqs
    have hs1 : s < 1 := hshigh.trans_le (min_le_left 1 b)
    have hsb : s < b := hshigh.trans_le (min_le_right 1 b)
    have hF : 1 < ellipticDysonScalar ρ z η s := by
      have hh := ellipticDysonScalar_strictMonoOn hρ hρ1 hη z
        ⟨hq.1.1.le,hq.1.2⟩ ⟨hs0.le,hs1⟩ hqs
      rwa [hq.2] at hh
    have hnear := (ellipticDysonScalar_height_continuous ρ z s).continuousAt.eventually
      (lt_mem_nhds hF)
    filter_upwards [lt_mem_nhds hη,hnear] with t ht hFt
    have hr := ellipticDysonParameter_spec hρ hρ1 ht z
    have hrlt : ellipticDysonParameter ρ z t < s := by
      by_contra hn
      have hh := (ellipticDysonScalar_strictMonoOn hρ hρ1 ht z).monotoneOn
        ⟨hs0.le,hs1⟩ ⟨hr.1.1.le,hr.1.2⟩ (le_of_not_gt hn)
      rw [hr.2] at hh
      linarith
    exact hrlt.trans hsb

theorem ellipticDysonV_continuousAt {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) : ContinuousAt (ellipticDysonV ρ z) η := by
  unfold ellipticDysonV
  have hr := ellipticDysonParameter_spec hρ hρ1 hη z
  exact (continuousAt_id.mul (ellipticDysonParameter_continuousAt hρ hρ1 hη z)).div
    (continuousAt_const.sub (ellipticDysonParameter_continuousAt hρ hρ1 hη z))
    (sub_pos.mpr hr.1.2).ne'

theorem ellipticDysonPotential_continuousAt {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) : ContinuousAt (ellipticDysonPotential ρ z) η := by
  let r := ellipticDysonParameter ρ z
  have hc : ContinuousAt r η := ellipticDysonParameter_continuousAt hρ hρ1 hη z
  have hr := ellipticDysonParameter_spec hρ hρ1 hη z
  have hp : 1+ρ*r η ≠ 0 := (show 0 < 1+ρ*r η by
    nlinarith [mul_nonneg hρ hr.1.1.le]).ne'
  have hm : 1-ρ*r η ≠ 0 := (dysonRatio_numerator_pos
    (show |ρ| ≤ 1 by simpa [abs_of_nonneg hρ] using hρ1.le) ⟨hr.1.1.le,hr.1.2⟩).ne'
  unfold ellipticDysonPotential ellipticDysonObjective ellipticDysonZeroObjective
  change ContinuousAt (fun η => (-Real.log (r η)+z.re^2*r η/(1+ρ*r η)+
    z.im^2*r η/(1-ρ*r η)-1)/2+η^2*r η/(2*(1-r η))) η
  apply ContinuousAt.add
  · exact (((hc.log hr.1.1.ne').neg.add
      ((continuousAt_const.mul hc).div (continuousAt_const.add (continuousAt_const.mul hc)) hp)).add
      ((continuousAt_const.mul hc).div (continuousAt_const.sub (continuousAt_const.mul hc)) hm)).sub_const 1 |>.div_const 2
  · apply ((continuousAt_id.pow 2).mul hc).div
      (continuousAt_const.mul (continuousAt_const.sub hc))
    exact mul_ne_zero (by norm_num) (sub_pos.mpr hr.1.2).ne'

end EllipticLaw
