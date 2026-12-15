module

public import EllipticLaw.Appendix.CoefficientPointwiseBounds

/-! # A Frobenius upper bound for a bilinear form under independent coordinate laws -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem coordinateBilinearForm_secondMoment_upper {d e : ℕ}
    (μ : Measure (Coordinates d)) (ν : Measure (Coordinates e))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp (fun x : Coordinates d => x) 2 μ) (hν : MemLp (fun x : Coordinates e => x) 2 ν)
    (K : Fin d → Fin e → ℂ) :
    Integrable (fun p => ‖coordinateBilinearForm K p.1 p.2‖^2) (μ.prod ν) ∧
    (∫ p, ‖coordinateBilinearForm K p.1 p.2‖^2 ∂(μ.prod ν)) ≤
      coefficientEnergy (fun ij : Fin d × Fin e => K ij.1 ij.2)*
        (∫ x : Coordinates d, ‖x‖^2 ∂μ)*(∫ y : Coordinates e, ‖y‖^2 ∂ν) := by
  let E := coefficientEnergy (fun ij : Fin d × Fin e => K ij.1 ij.2)
  have hE : 0 ≤ E := coefficientEnergy_nonneg _
  have hiμ := memLp_norm_square_integrable hμ
  have hiν := memLp_norm_square_integrable hν
  have hI : Integrable (fun p : Coordinates d × Coordinates e => E*(‖p.1‖^2*‖p.2‖^2)) (μ.prod ν) :=
    (hiμ.mul_prod hiν).const_mul E
  have hp : ∀ p : Coordinates d × Coordinates e,
      ‖coordinateBilinearForm K p.1 p.2‖^2 ≤ E*(‖p.1‖^2*‖p.2‖^2) := by
    intro p
    exact coordinateBilinearForm_norm_sq_le K p.1 p.2
  have hi : Integrable (fun p : Coordinates d × Coordinates e => ‖coordinateBilinearForm K p.1 p.2‖^2) (μ.prod ν) := by
    apply hI.mono' (by unfold coordinateBilinearForm; fun_prop)
    filter_upwards [] with p
    change ‖‖coordinateBilinearForm K p.1 p.2‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp p
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ p : Coordinates d × Coordinates e, E*(‖p.1‖^2*‖p.2‖^2) ∂(μ.prod ν) := integral_mono hi hI hp
    _ = _ := by
      rw [integral_const_mul,integral_prod_mul (μ := μ) (ν := ν)
        (fun x : Coordinates d => ‖x‖^2) (fun y : Coordinates e => ‖y‖^2)]
      ring

end EllipticLaw
