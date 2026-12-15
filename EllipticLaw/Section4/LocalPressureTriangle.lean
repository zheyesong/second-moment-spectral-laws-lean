module

public import EllipticLaw.Section4.MarginalPressureError

/-! # Local integral comparison through the deterministic mean potential -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

theorem local_pressure_triangle {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (f m p : Z → ℝ)
    (hFP : Integrable (fun z => |f z - p z|) ν)
    (hMP : Integrable (fun z => |m z - p z|) ν)
    (hFM : Measurable (fun z => f z - m z)) :
    Integrable (fun z => |f z - m z|) ν ∧
      (∫ z, |f z - p z| ∂ν) ≤ (∫ z, |f z - m z| ∂ν) + ∫ z, |m z - p z| ∂ν := by
  have hSum : Integrable (fun z => |f z - p z| + |m z - p z|) ν := hFP.add hMP
  have hBound (z : Z) : |f z - m z| ≤ |f z - p z| + |m z - p z| := by
    calc
      _ = |(f z - p z) + (p z - m z)| := by congr 1; ring
      _ ≤ |f z - p z| + |p z - m z| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (p z) (m z)]
  have hi : Integrable (fun z => |f z - m z|) ν :=
    hSum.mono_nonneg hFM.abs.aestronglyMeasurable
      (ae_of_all ν (fun z => abs_nonneg _)) (ae_of_all ν hBound)
  refine ⟨hi, ?_⟩
  have hSum' : Integrable (fun z => |f z - m z| + |m z - p z|) ν := hi.add hMP
  calc
    _ ≤ ∫ z, (|f z - m z| + |m z - p z|) ∂ν := integral_mono hFP hSum' (fun z => by
      calc
        _ = |(f z - m z) + (m z - p z)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _)
    _ = _ := integral_add hi hMP

end EllipticLaw.Section4
