module

public import EllipticLaw.Appendix.CanonicalSupport

/-!
# Appendix A.1: active configurations and induced permutations

An unordered active block support together with an admissible orientation is
equivalent to a permutation of its active vertex set.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace EllipticLaw

variable {n : ℕ}

abbrev ActiveConfiguration (I : Finset (Fin n)) :=
  {p : (B : Finset (MatrixBlockIndex n)) × ActiveCyclePermutation B // supportVertices p.1 = I}

noncomputable instance activeConfigurationFintype (I : Finset (Fin n)) :
    Fintype (ActiveConfiguration I) := Fintype.ofFinite _

def ActiveConfiguration.fullPermutation {I : Finset (Fin n)} (C : ActiveConfiguration I) :
    Equiv.Perm (Fin n) :=
  C.1.2.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices C.1.1))

theorem ActiveConfiguration.fullCompatible {I : Finset (Fin n)} (C : ActiveConfiguration I) :
    SupportCompatible C.fullPermutation C.1.1 := C.1.2.property

theorem ActiveConfiguration.full_preserves {I : Finset (Fin n)} (C : ActiveConfiguration I)
    (i : Fin n) : C.fullPermutation i ∈ I ↔ i ∈ I := by
  have hv (j : Fin n) : j ∈ I ↔ j ∈ supportVertices C.1.1 :=
    Iff.of_eq (congrArg (fun J : Finset (Fin n) => j ∈ J) C.property.symm)
  exact (hv _).trans ((C.fullCompatible.active_vertices_iff i).trans (hv i).symm)

theorem ActiveConfiguration.full_outside {I : Finset (Fin n)} (C : ActiveConfiguration I)
    (i : Fin n) (hi : i ∉ I) : C.fullPermutation i = i := by
  have hiB : i ∉ supportVertices C.1.1 := by rwa [C.property]
  exact subtypeCongr_identity_on_complement (supportVertices C.1.1) C.1.2.1 i hiB

def ActiveConfiguration.permutation {I : Finset (Fin n)} (C : ActiveConfiguration I) :
    Equiv.Perm {i // i ∈ I} := C.fullPermutation.subtypePerm C.full_preserves

theorem ActiveConfiguration.blockSet_eq_canonical {I : Finset (Fin n)}
    (C : ActiveConfiguration I) : C.1.1 = cycleBlockSupport I C.fullPermutation := by
  exact C.fullCompatible.cycleBlockSupport_eq.symm.trans
    (congrArg (fun J => cycleBlockSupport J C.fullPermutation) C.property)

theorem ActiveConfiguration.full_injective (I : Finset (Fin n)) :
    Function.Injective (ActiveConfiguration.fullPermutation (I := I)) := by
  rintro ⟨⟨B, ρ⟩, hB⟩ ⟨⟨C, η⟩, hC⟩ h
  have hBC : B = C := by
    have hb := ρ.property.cycleBlockSupport_eq.symm.trans
      (congrArg (fun J => cycleBlockSupport J
        (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)))) hB)
    have hc := η.property.cycleBlockSupport_eq.symm.trans
      (congrArg (fun J => cycleBlockSupport J
        (η.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices C)))) hC)
    change (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) =
      η.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices C)) at h
    exact hb.trans ((congrArg (cycleBlockSupport I) h).trans hc.symm)
  cases hBC
  apply Subtype.ext
  have hρη : ρ = η := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have he := congrArg (fun σ : Equiv.Perm (Fin n) => σ i.val) h
    change (ρ.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) i =
      (η.1.subtypeCongr (1 : Equiv.Perm (InactiveVertices B))) i at he
    simpa only [Equiv.Perm.subtypeCongr.left_apply_subtype] using he
  exact congrArg (fun p => Sigma.mk B p) hρη

theorem ActiveConfiguration.permutation_injective (I : Finset (Fin n)) :
    Function.Injective (ActiveConfiguration.permutation (I := I)) := by
  intro C E h
  apply ActiveConfiguration.full_injective I
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ I
  · have he := congrArg (fun ρ : Equiv.Perm {i // i ∈ I} => (ρ ⟨i, hi⟩).val) h
    exact he
  · rw [C.full_outside i hi, E.full_outside i hi]

def activeConfigurationOfPermutation (I : Finset (Fin n))
    (ρ : Equiv.Perm {i // i ∈ I}) : ActiveConfiguration I := by
  let σ := ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})
  let B := cycleBlockSupport I σ
  have hB := cycleBlockSupport_subtypeCongr_compatible I ρ
  have hv : supportVertices B = I := supportVertices_cycleBlockSupport I σ
    (subtypeCongr_active_vertices I ρ)
  exact ⟨⟨B, ⟨hB.activePermutation, hB.erase_inactive⟩⟩, hv⟩

theorem activeConfigurationOfPermutation_full (I : Finset (Fin n))
    (ρ : Equiv.Perm {i // i ∈ I}) :
    (activeConfigurationOfPermutation I ρ).fullPermutation =
      ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I}) := by
  let σ := ρ.subtypeCongr (1 : Equiv.Perm {i // i ∉ I})
  let B := cycleBlockSupport I σ
  have hB : SupportCompatible σ B := cycleBlockSupport_subtypeCongr_compatible I ρ
  have hv : supportVertices B = I := supportVertices_cycleBlockSupport I σ
    (subtypeCongr_active_vertices I ρ)
  have hc : hB.complementPermutation = 1 := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    change σ i = i.val
    exact subtypeCongr_identity_on_complement I ρ i (by simpa only [hv] using i.property)
  change hB.activePermutation.subtypeCongr (1 : Equiv.Perm (InactiveVertices B)) = σ
  rw [← hc]
  exact hB.permutation_eq_subtypeCongr

theorem activeConfigurationOfPermutation_permutation (I : Finset (Fin n))
    (ρ : Equiv.Perm {i // i ∈ I}) : (activeConfigurationOfPermutation I ρ).permutation = ρ := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  change (activeConfigurationOfPermutation I ρ).fullPermutation i = (ρ i).val
  rw [activeConfigurationOfPermutation_full, Equiv.Perm.subtypeCongr.left_apply_subtype]

def activeConfigurationEquiv (I : Finset (Fin n)) :
    ActiveConfiguration I ≃ Equiv.Perm {i // i ∈ I} :=
  Equiv.ofBijective ActiveConfiguration.permutation
    ⟨ActiveConfiguration.permutation_injective I,
      fun ρ => ⟨activeConfigurationOfPermutation I ρ, activeConfigurationOfPermutation_permutation I ρ⟩⟩

theorem sum_activeConfiguration (I : Finset (Fin n))
    (f : (B : Finset (MatrixBlockIndex n)) → ActiveCyclePermutation B → ℝ) :
    (∑ C : ActiveConfiguration I, f C.1.1 C.1.2) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (MatrixBlockIndex n) => supportVertices B = I),
        ∑ ρ : ActiveCyclePermutation B, f B ρ := by
  classical
  let e := Equiv.subtypeSigmaEquiv (fun B : Finset (MatrixBlockIndex n) => ActiveCyclePermutation B)
    (fun B => supportVertices B = I)
  calc
    _ = ∑ p : (B : {B : Finset (MatrixBlockIndex n) // supportVertices B = I}) ×
        ActiveCyclePermutation B.1, f p.1.1 p.2 :=
      e.sum_comp (fun p => f p.1.1 p.2)
    _ = ∑ B : {B : Finset (MatrixBlockIndex n) // supportVertices B = I},
        ∑ ρ : ActiveCyclePermutation B.1, f B.1 ρ := Fintype.sum_sigma _
    _ = _ := (Finset.sum_subtype
      (Finset.univ.filter (fun B : Finset (MatrixBlockIndex n) => supportVertices B = I))
      (fun _ => by simp)
      (fun B : Finset (MatrixBlockIndex n) => ∑ ρ : ActiveCyclePermutation B, f B ρ)).symm

theorem ActiveConfiguration.activity_eq (S : Profile (Fin n)) {I : Finset (Fin n)}
    (C : ActiveConfiguration I) :
    (∏ i : ActiveVertices C.1.1, S (C.1.2.1 i) i) =
      ∏ i : {i // i ∈ I}, S (C.permutation i) i := by
  classical
  let g (i : Fin n) : ℝ := S (C.fullPermutation i) i
  calc
    _ = ∏ i : ActiveVertices C.1.1, g i := by
      apply Finset.prod_congr rfl
      intro i _
      unfold g ActiveConfiguration.fullPermutation
      rw [Equiv.Perm.subtypeCongr.left_apply_subtype]
    _ = ∏ i ∈ supportVertices C.1.1, g i :=
      (Finset.prod_subtype _ (fun _ => Iff.rfl) g).symm
    _ = ∏ i ∈ I, g i := congrArg (fun J : Finset (Fin n) => ∏ i ∈ J, g i) C.property
    _ = _ := Finset.prod_subtype I (fun _ => Iff.rfl) g

theorem ActiveConfiguration.full_as_extension {I : Finset (Fin n)} (C : ActiveConfiguration I) :
    C.fullPermutation = C.permutation.subtypeCongr (1 : Equiv.Perm {i // i ∉ I}) := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ I
  · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hi]
    rfl
  · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi]
    exact C.full_outside i hi

end EllipticLaw
