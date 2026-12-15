module

public import EllipticLaw.Appendix.FutureAveragingGeometry

/-! # The future averages form the finite-product Doob process -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {E : Fin N → Type*} [∀ i, MeasurableSpace (E i)]

theorem futureAverage_update_future
    (μ : (i : Fin N) → Measure (E i)) (F : ((i : Fin N) → E i) → ℝ)
    (k : ℕ) (x : (i : Fin N) → E i) (i : Fin N) (hi : k ≤ i.val) (z : E i) :
    futureAverage μ F k (Function.update x i z) = futureAverage μ F k x := by
  unfold futureAverage
  congr 1
  funext y
  rw [fixedPrefix_update_base_future k x y i hi z]

theorem futureAverage_coherence (μ : (i : Fin N) → Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {F : ((i : Fin N) → E i) → ℝ}
    (k : ℕ) (hk : k < N) (x : (i : Fin N) → E i)
    (hi : Integrable (fun y => F (fixedPrefix k x y)) (Measure.pi μ)) :
    Integrable (fun z : E ⟨k, hk⟩ => futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z)) (μ ⟨k, hk⟩) ∧
      (∫ z : E ⟨k, hk⟩, futureAverage μ F (k + 1) (Function.update x ⟨k, hk⟩ z) ∂μ ⟨k, hk⟩) =
        futureAverage μ F k x := by
  let i : Fin N := ⟨k, hk⟩
  let G : ((j : Fin N) → E j) → ℝ := fun y => F (fixedPrefix k x y)
  let J : (((j : Fin N) → E j) × E i) → ℝ := fun p => G (Function.update p.1 i p.2)
  have hMP := coordinateResampling_measurePreserving μ i
  have hJi : Integrable J ((Measure.pi μ).prod (μ i)) := hMP.integrable_comp_of_integrable hi
  have he (y : (j : Fin N) → E j) (z : E i) :
      J (y, z) = F (fixedPrefix (k + 1) (Function.update x i z) y) := by
    dsimp only [J, G]
    rw [fixedPrefix_update_future k x y i le_rfl z, fixedPrefix_succ_update k hk x y z]
  have hfun : (fun z : E i => futureAverage μ F (k + 1) (Function.update x i z)) =
      (fun z => ∫ y, J (y, z) ∂Measure.pi μ) := by
    funext z
    unfold futureAverage
    congr 1
    funext y
    exact (he y z).symm
  constructor
  · rw [hfun]
    exact hJi.integral_prod_right
  · rw [hfun, ← integral_prod_symm J hJi]
    exact integral_comp_measurePreserving hMP hi.aestronglyMeasurable

end EllipticLaw
