module

public import EllipticLaw.Appendix.MixtureError
public import EllipticLaw.Appendix.TensorMoments

/-! # Independent L2 factors form an L2 tensor product -/

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem tensor_memLp_two {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : (i : ι) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → E i → ℂ) (hf : ∀ i, MemLp (f i) 2 (μ i)) :
    MemLp (fun x : (i : ι) → E i => ∏ i, f i (x i)) 2 (Measure.pi μ) := by
  have hsm : AEStronglyMeasurable (fun x : (i : ι) → E i => ∏ i, f i (x i)) (Measure.pi μ) := by
    apply Finset.aestronglyMeasurable_fun_prod
    intro i _
    exact (hf i).aestronglyMeasurable.comp_measurePreserving (measurePreserving_eval μ i)
  apply (memLp_two_iff_integrable_sq_norm hsm).mpr
  simpa only [norm_prod, Finset.prod_pow] using!
    Integrable.fintype_prod_dep (fun i => memLp_norm_square_integrable (hf i))

end EllipticLaw
