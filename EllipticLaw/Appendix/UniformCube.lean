module

public import EllipticLaw.Appendix.LawMixtures

/-! # Appendix A.5: uniform laws on centered cubes of the fixed real support -/

@[expose] public section

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

def coordinateCube (d : ℕ) (R : ℝ) : Set (Coordinates d) := {x | ∀ i, |x i| ≤ R}

theorem coordinateCube_measurable (d : ℕ) (R : ℝ) : MeasurableSet (coordinateCube d R) := by
  have he : coordinateCube d R = ⋂ i : Fin d, {x : Coordinates d | |x i| ≤ R} := by
    ext x
    simp only [coordinateCube, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)

theorem coordinateCube_volume (d : ℕ) (R : ℝ) :
    volume (coordinateCube d R) = ENNReal.ofReal (2 * R) ^ d := by
  have he : coordinateCube d R = WithLp.ofLp ⁻¹' Set.pi Set.univ (fun _ : Fin d => Set.Icc (-R) R) := by
    ext x
    change (∀ i, |x i| ≤ R) ↔ ∀ i ∈ (Set.univ : Set (Fin d)), -R ≤ x i ∧ x i ≤ R
    simp only [Set.mem_univ, forall_const, abs_le]
  rw [he, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    ((MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet), volume_pi_pi]
  simp [Real.volume_Icc, two_mul]

theorem coordinateCube_volume_ne_zero (d : ℕ) {R : ℝ} (hR : 0 < R) :
    volume (coordinateCube d R) ≠ 0 := by
  rw [coordinateCube_volume]
  exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))

theorem coordinateCube_volume_ne_top (d : ℕ) (R : ℝ) :
    volume (coordinateCube d R) ≠ ⊤ := by
  rw [coordinateCube_volume]
  finiteness

theorem coordinateCube_norm_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Coordinates d}
    (hx : x ∈ coordinateCube d R) : ‖x‖ ≤ ((d : ℝ) + 1) * R := by
  have hs : ‖x‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _ : Fin d, R ^ 2 :=
        Finset.sum_le_sum (fun i _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).mpr (hx i))
      _ = _ := by simp
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (d : ℝ)]
  have hb := mul_le_mul_of_nonneg_right hd (sq_nonneg R)
  have ht : 0 ≤ ((d : ℝ) + 1) * R := by positivity
  nlinarith [norm_nonneg x]

theorem norm_le_mem_coordinateCube {d : ℕ} {R : ℝ} {x : Coordinates d} (hx : ‖x‖ ≤ R) :
    x ∈ coordinateCube d R := by
  intro i
  exact (PiLp.norm_apply_le x i).trans hx

def uniformCube (d : ℕ) (R : ℝ) : Measure (Coordinates d) := cond volume (coordinateCube d R)

theorem uniformCube_probability (d : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformCube d R) :=
  cond_isProbabilityMeasure_of_finite (coordinateCube_volume_ne_zero d hR) (coordinateCube_volume_ne_top d R)

theorem uniformCube_ae_mem (d : ℕ) (R : ℝ) :
    ∀ᵐ x ∂uniformCube d R, x ∈ coordinateCube d R := ae_cond_mem (coordinateCube_measurable d R)

theorem uniformCube_norm_le (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ x ∂uniformCube d R, ‖x‖ ≤ ((d : ℝ) + 1) * R :=
  (uniformCube_ae_mem d R).mono (fun _ hx => coordinateCube_norm_le hR hx)

theorem uniformCube_memLp (d : ℕ) {R : ℝ} (hR : 0 < R) :
    MemLp (fun x : Coordinates d => x) 2 (uniformCube d R) := by
  have := uniformCube_probability d hR
  exact MemLp.of_bound aestronglyMeasurable_id (((d : ℝ) + 1) * R) (uniformCube_norm_le d hR.le)

theorem coordinateCube_neg_preimage (d : ℕ) (R : ℝ) :
    (fun x : Coordinates d => -x) ⁻¹' coordinateCube d R = coordinateCube d R := by
  ext x
  simp [coordinateCube]

theorem uniformCube_neg_map (d : ℕ) (R : ℝ) :
    Measure.map (fun x : Coordinates d => -x) (uniformCube d R) = uniformCube d R := by
  have h := (measurePreserving_neg (volume : Measure (Coordinates d))).restrict_preimage
    (coordinateCube_measurable d R)
  rw [coordinateCube_neg_preimage] at h
  exact (h.smul_measure ((volume (coordinateCube d R))⁻¹)).map_eq

theorem uniformCube_centered (d : ℕ) (R : ℝ) :
    (∫ x : Coordinates d, x ∂uniformCube d R) = 0 := by
  have h := integral_map (μ := uniformCube d R) (f := fun x : Coordinates d => x)
    (show Measurable (fun x : Coordinates d => -x) from measurable_neg).aemeasurable aestronglyMeasurable_id
  rw [uniformCube_neg_map, integral_neg] at h
  ext i
  have he := congrArg (fun x : Coordinates d => x i) h
  change _ = (0 : ℝ)
  simp only [PiLp.neg_apply] at he
  linarith

theorem uniformCube_density_bound (d : ℕ) (R : ℝ) :
    uniformCube d R ≤ (volume (coordinateCube d R))⁻¹ • volume :=
  smul_le_smul_left _ Measure.restrict_le_self


theorem uniformCube_density_le_one (d : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    uniformCube d R ≤ volume := by
  apply (uniformCube_density_bound d R).trans
  have hv : (1 : ℝ≥0∞) ≤ volume (coordinateCube d R) := by
    rw [coordinateCube_volume]
    apply one_le_pow₀
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  have hi : (volume (coordinateCube d R))⁻¹ ≤ (1 : ℝ≥0∞) := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr hv
  intro T
  change (volume (coordinateCube d R))⁻¹ * volume T ≤ volume T
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (show (0 : ℝ≥0∞) ≤ volume T from zero_le)

theorem integral_square_le_of_ae_norm_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F]
    {f : Ω → F} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ C ^ 2 := by
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (integrable_const (C ^ 2)) (hf.mono (fun x hx => (sq_le_sq₀ (norm_nonneg _) hC).mpr hx))
  simpa only [integral_const, probReal_univ, one_smul] using h

theorem uniformCube_linear_square_le {d : ℕ} (L : Coordinates d →L[ℝ] ℂ)
    {R : ℝ} (hR : 0 < R) :
    (∫ x, ‖L x‖ ^ 2 ∂uniformCube d R) ≤ (‖L‖ * (((d : ℝ) + 1) * R)) ^ 2 := by
  have := uniformCube_probability d hR
  apply integral_square_le_of_ae_norm_bound _ (by positivity)
  exact (uniformCube_norm_le d hR.le).mono (fun x hx => L.le_opNorm_of_le hx)

theorem uniformCube_product_square_le {d : ℕ} (L K : Coordinates d →L[ℝ] ℂ)
    {R : ℝ} (hR : 0 < R) :
    (∫ x, ‖L x * K x‖ ^ 2 ∂uniformCube d R) ≤
      (‖L‖ * ‖K‖ * (((d : ℝ) + 1) * R) ^ 2) ^ 2 := by
  have := uniformCube_probability d hR
  apply integral_square_le_of_ae_norm_bound _ (by positivity)
  filter_upwards [uniformCube_norm_le d hR.le] with x hx
  rw [norm_mul]
  have h := mul_le_mul (L.le_opNorm_of_le hx) (K.le_opNorm_of_le hx) (norm_nonneg _) (by positivity)
  nlinarith

end EllipticLaw
