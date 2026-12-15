module

public import EllipticLaw.Appendix.SmallBallIndependentDifference
public import Mathlib.MeasureTheory.Group.Measure

/-! # Density and second-moment bounds survive taking independent differences -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateDifferenceLaw_density {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] {D : ℝ≥0} (hD : μ ≤ (D : ℝ≥0∞) • volume) :
    coordinateDifferenceLaw μ ≤ (D : ℝ≥0∞) • volume := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [coordinateDifferenceLaw,Measure.map_apply (by fun_prop) hE]
  let S : Set (Coordinates d × Coordinates d) := {p | p.2-p.1 ∈ E}
  have hS : MeasurableSet S := hE.preimage (by fun_prop)
  have hfib : ∀ y ∈ (Set.univ : Set (Coordinates d)), μ (Prod.mk y ⁻¹' S) ≤
      (D : ℝ≥0∞)*volume E := by
    intro y _
    have hv : volume (Prod.mk y ⁻¹' S) = volume E := by
      change volume ((fun x : Coordinates d => x-y) ⁻¹' E) = volume E
      rw [← Measure.map_apply (by fun_prop) hE,map_sub_right_eq_self]
    exact (hD _).trans_eq (by rw [Measure.smul_apply,smul_eq_mul,hv])
  have hh := product_fiber_measure_bound μ μ hS MeasurableSet.univ
    (show S ⊆ Set.univ ×ˢ Set.univ from fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩) hfib
  have he : (fun p : Coordinates d × Coordinates d => p.2-p.1) ⁻¹' E = S := by ext p; rfl
  rw [he]
  simpa only [measure_univ,one_mul,Measure.smul_apply,smul_eq_mul] using hh

theorem coordinateDifferenceLaw_memLp {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    MemLp (fun x : Coordinates d => x) 2 (coordinateDifferenceLaw μ) := by
  rw [coordinateDifferenceLaw]
  apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
  exact (hμ.comp_snd μ).sub (hμ.comp_fst μ)

theorem coordinateDifferenceLaw_secondMoment_bound {d : ℕ} (μ : Measure (Coordinates d))
    [IsProbabilityMeasure μ] (hμ : MemLp (fun x : Coordinates d => x) 2 μ) :
    (∫ x : Coordinates d, ‖x‖^2 ∂(coordinateDifferenceLaw μ)) ≤
      4 * ∫ x : Coordinates d, ‖x‖^2 ∂μ := by
  have hi := memLp_norm_square_integrable hμ
  have hid := memLp_norm_square_integrable ((hμ.comp_snd μ).sub (hμ.comp_fst μ))
  have hm : Integrable (fun p : Coordinates d × Coordinates d => 2*‖p.2‖^2+2*‖p.1‖^2) (μ.prod μ) :=
    ((hi.comp_snd μ).const_mul 2).add ((hi.comp_fst μ).const_mul 2)
  rw [coordinateDifferenceLaw,integral_map (by fun_prop) (by fun_prop)]
  calc
    _ ≤ ∫ p : Coordinates d × Coordinates d, 2*‖p.2‖^2+2*‖p.1‖^2 ∂(μ.prod μ) := by
      apply integral_mono hid hm
      intro p
      change ‖p.2-p.1‖^2 ≤ 2*‖p.2‖^2+2*‖p.1‖^2
      have hh := norm_sub_le p.2 p.1
      nlinarith [sq_nonneg (‖p.2‖-‖p.1‖),norm_nonneg (p.2-p.1),norm_nonneg p.1,norm_nonneg p.2]
    _ = _ := by
      rw [integral_add ((hi.comp_snd μ).const_mul 2) ((hi.comp_fst μ).const_mul 2),
        integral_const_mul,integral_const_mul,integral_prod _ (hi.comp_snd μ),
        integral_prod _ (hi.comp_fst μ)]
      simp
      ring

end EllipticLaw
