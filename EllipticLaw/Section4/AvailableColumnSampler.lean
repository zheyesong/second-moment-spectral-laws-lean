module

public import EllipticLaw.Section4.SequentialReferenceEntropy
public import Mathlib.GroupTheory.Perm.Support

/-! # The weighted reference choice among currently available columns -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def availableColumnWeight (w : Profile ι) (F used : Finset ι) (i j : ι) : ℝ :=
  if j ∈ F ∧ j ∉ used then w i j else 0

def availableColumnTotal (w : Profile ι) (F used : Finset ι) (i : ι) : ℝ :=
  ∑ j, availableColumnWeight w F used i j

theorem availableColumnWeight_nonneg (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i j : ι) : 0 ≤ availableColumnWeight w F used i j := by
  unfold availableColumnWeight
  split_ifs
  · exact hw i j
  · exact le_rfl

theorem availableColumnTotal_nonneg (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i : ι) : 0 ≤ availableColumnTotal w F used i :=
  Finset.sum_nonneg (fun j _ => availableColumnWeight_nonneg w hw F used i j)

theorem selected_weight_le_available (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i j : ι) (hjF : j ∈ F) (hjU : j ∉ used) :
    w i j ≤ availableColumnTotal w F used i := by
  have hh := Finset.single_le_sum (s := Finset.univ)
    (fun k _ => availableColumnWeight_nonneg w hw F used i k) (Finset.mem_univ j)
  simpa only [availableColumnWeight, if_pos (show j ∈ F ∧ j ∉ used from ⟨hjF, hjU⟩), availableColumnTotal] using hh

def availableColumnLaw (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i : ι) : FiniteLaw ι :=
  if i ∈ F then
    if h : 0 < availableColumnTotal w F used i then
      normalizedWeightLaw (availableColumnWeight w F used i)
        (availableColumnWeight_nonneg w hw F used i) h
    else FiniteLaw.dirac i
  else FiniteLaw.dirac i

theorem availableColumnLaw_mass_of_active (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i j : ι) (hi : i ∈ F)
    (hT : 0 < availableColumnTotal w F used i) :
    (availableColumnLaw w hw F used i).mass j =
      availableColumnWeight w F used i j / availableColumnTotal w F used i := by
  unfold availableColumnLaw
  rw [if_pos hi, dif_pos hT]
  rfl

theorem availableColumnLaw_selected_pos (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i j : ι) (hi : i ∈ F) (hjF : j ∈ F) (hjU : j ∉ used)
    (hwij : 0 < w i j) : 0 < (availableColumnLaw w hw F used i).mass j := by
  have hT : 0 < availableColumnTotal w F used i :=
    hwij.trans_le (selected_weight_le_available w hw F used i j hjF hjU)
  rw [availableColumnLaw_mass_of_active w hw F used i j hi hT]
  rw [availableColumnWeight, if_pos ⟨hjF, hjU⟩]
  exact div_pos hwij hT

theorem availableColumnLaw_inactive (w : Profile ι) (hw : ∀ i j, 0 ≤ w i j)
    (F used : Finset ι) (i : ι) (hi : i ∉ F) :
    availableColumnLaw w hw F used i = FiniteLaw.dirac i := by
  simp only [availableColumnLaw, if_neg hi]

end EllipticLaw.Section4
