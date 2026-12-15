module

public import EllipticLaw.Appendix.EllipticDysonSolution

/-! # The scalar Dyson variational potential

The positive-height scalar solution minimizes an explicit real objective.
A scaled zero-height trial parameter then bounds the regularization cost by
exactly the height, without differentiating the implicitly defined solution.
-/

@[expose] public section
noncomputable section

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def ellipticDysonZeroObjective (ρ : ℝ) (z : ℂ) (r : ℝ) : ℝ :=
  (-Real.log r+z.re^2*r/(1+ρ*r)+z.im^2*r/(1-ρ*r)-1)/2

def ellipticDysonObjective (ρ : ℝ) (z : ℂ) (η r : ℝ) : ℝ :=
  ellipticDysonZeroObjective ρ z r+η^2*r/(2*(1-r))

def ellipticDysonPotential (ρ : ℝ) (z : ℂ) (η : ℝ) : ℝ :=
  ellipticDysonObjective ρ z η (ellipticDysonParameter ρ z η)

theorem hasDerivAt_ellipticDysonObjective (ρ : ℝ) (z : ℂ) (η r : ℝ)
    (hr : r ≠ 0) (hu : 1-r ≠ 0) (hp : 1+ρ*r ≠ 0) (hm : 1-ρ*r ≠ 0) :
    HasDerivAt (ellipticDysonObjective ρ z η)
      ((ellipticDysonScalar ρ z η r-1)/(2*r)) r := by
  have hlog := (hasDerivAt_id r).log hr
  have hx := ((hasDerivAt_id r).div
    (((hasDerivAt_id r).const_mul ρ).const_add 1) hp).const_mul (z.re^2)
  have hy := ((hasDerivAt_id r).div
    ((hasDerivAt_const r 1).sub ((hasDerivAt_id r).const_mul ρ)) hm).const_mul (z.im^2)
  have hη := ((hasDerivAt_id r).div
    ((hasDerivAt_const r 1).sub (hasDerivAt_id r)) hu).const_mul (η^2/2)
  have hh := (((hlog.neg.add hx).add hy).sub_const 1).div_const 2 |>.add hη
  convert hh using 1
  · ext s
    dsimp [ellipticDysonObjective, ellipticDysonZeroObjective]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · dsimp [ellipticDysonScalar, dysonRatio]
    simp only [neg_mul, one_mul, ← sub_eq_add_neg]
    field_simp [hr,hu,hp,hm]
    <;> ring

theorem ellipticDysonObjective_continuousOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (z : ℂ) (η : ℝ) : ContinuousOn (ellipticDysonObjective ρ z η) (Set.Ioo (0:ℝ) 1) := by
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  intro r hr
  exact (hasDerivAt_ellipticDysonObjective ρ z η r hr.1.ne' (sub_pos.mpr hr.2).ne'
    (dysonRatio_denominator_pos ha ⟨hr.1.le,hr.2⟩).ne'
    (dysonRatio_numerator_pos ha ⟨hr.1.le,hr.2⟩).ne').continuousAt.continuousWithinAt

theorem ellipticDysonObjective_minimum {ρ η : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (z : ℂ) (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ellipticDysonPotential ρ z η ≤ ellipticDysonObjective ρ z η r := by
  let q := ellipticDysonParameter ρ z η
  have hq := ellipticDysonParameter_spec hρ hρ1 hη z
  have ha : |ρ| ≤ 1 := by simpa [abs_of_nonneg hρ] using hρ1.le
  have hd (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :=
    hasDerivAt_ellipticDysonObjective ρ z η s hs.1.ne' (sub_pos.mpr hs.2).ne'
      (dysonRatio_denominator_pos ha ⟨hs.1.le,hs.2⟩).ne'
      (dysonRatio_numerator_pos ha ⟨hs.1.le,hs.2⟩).ne'
  have hmono := (ellipticDysonScalar_strictMonoOn hρ hρ1 hη z).monotoneOn
  change ellipticDysonObjective ρ z η q ≤ ellipticDysonObjective ρ z η r
  by_cases hle : q ≤ r
  · have hsub : Set.Icc q r ⊆ Set.Ioo (0:ℝ) 1 :=
      fun s hs => ⟨hq.1.1.trans_le hs.1,hs.2.trans_lt hr.2⟩
    have hh := monotoneOn_of_deriv_nonneg (convex_Icc q r)
      ((ellipticDysonObjective_continuousOn hρ hρ1 z η).mono hsub)
      (fun s hs => (hd s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := hsub (interior_subset hs)
        rw [(hd s hs').deriv]
        apply div_nonneg _ (by linarith [hs'.1])
        have hh := hmono ⟨hq.1.1.le,hq.1.2⟩ ⟨hs'.1.le,hs'.2⟩ (interior_subset hs).1
        rw [hq.2] at hh
        linarith)
    exact hh ⟨le_refl q,hle⟩ ⟨hle,le_refl r⟩ hle
  · have hle := le_of_not_ge hle
    have hsub : Set.Icc r q ⊆ Set.Ioo (0:ℝ) 1 :=
      fun s hs => ⟨hr.1.trans_le hs.1,hs.2.trans_lt hq.1.2⟩
    have hh := antitoneOn_of_deriv_nonpos (convex_Icc r q)
      ((ellipticDysonObjective_continuousOn hρ hρ1 z η).mono hsub)
      (fun s hs => (hd s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := hsub (interior_subset hs)
        rw [(hd s hs').deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hs'.1])
        have hh := hmono ⟨hs'.1.le,hs'.2⟩ ⟨hq.1.1.le,hq.1.2⟩ (interior_subset hs).2
        rw [hq.2] at hh
        linarith)
    exact hh ⟨le_refl r,hle⟩ ⟨hle,le_refl q⟩ hle

theorem ellipticDyson_firstRatio_mono {a r s : ℝ} (hrs : r ≤ s)
    (hr : 0 < 1+a*r) (hs : 0 < 1+a*s) :
    r/(1+a*r) ≤ s/(1+a*s) := by
  apply (div_le_div_iff₀ hr hs).mpr
  nlinarith

theorem ellipticDysonZeroObjective_log_bound {ρ r s : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : ℂ) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) :
    ellipticDysonZeroObjective ρ z r ≤ ellipticDysonZeroObjective ρ z s+
      Real.log (s/r)/2 := by
  have hs0 : 0 < s := hr.trans_le hrs
  have hρr : ρ*r < 1 := by nlinarith [mul_nonneg hρ hr.le]
  have hρs : ρ*s < 1 := by nlinarith [mul_nonneg hρ hs0.le]
  have hx := mul_le_mul_of_nonneg_left
    (ellipticDyson_firstRatio_mono (a := ρ) hrs (by nlinarith) (by nlinarith)) (sq_nonneg z.re)
  have hy := mul_le_mul_of_nonneg_left
    (ellipticDyson_firstRatio_mono (a := -ρ) hrs (by nlinarith) (by nlinarith)) (sq_nonneg z.im)
  rw [Real.log_div hs0.ne' hr.ne']
  unfold ellipticDysonZeroObjective
  simp only [← mul_div_assoc, neg_mul, ← sub_eq_add_neg] at hx hy
  linarith

theorem ellipticDysonPotential_le_trial_height {ρ η s : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (z : ℂ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ellipticDysonPotential ρ z η ≤ ellipticDysonZeroObjective ρ z s+η := by
  let r := s/(1+η)
  have hden : 0 < 1+η := by linarith
  have hr0 : 0 < r := div_pos hs0 hden
  have hrle : r ≤ s := by
    dsimp [r]
    exact (div_le_self hs0.le (by linarith : 1 ≤ 1+η))
  have hr1 : r < 1 := by dsimp [r]; exact (div_lt_one hden).mpr (by linarith)
  have hmin := ellipticDysonObjective_minimum hρ hρ1 hη z r ⟨hr0,hr1⟩
  have hzero := ellipticDysonZeroObjective_log_bound hρ hρ1 z hr0 hrle hs1
  have hlogeq : s/r = 1+η := by dsimp [r]; field_simp
  rw [hlogeq] at hzero
  have hcost : η^2*r/(2*(1-r)) ≤ η/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 2*(1-r))).mpr
    have hprod : (1+η)*r = s := by dsimp [r]; field_simp
    nlinarith
  have hlog : Real.log (1+η) ≤ η := by
    have hh := Real.log_le_sub_one_of_pos hden
    linarith
  unfold ellipticDysonObjective at hmin
  linarith

end EllipticLaw
