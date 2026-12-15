module

public import EllipticLaw.Basic
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # A normal-family convergence criterion from an analytic uniqueness set

Pointwise compactness supplies ultrafilter limits. Equicontinuity upgrades them
to locally uniform limits, and uniqueness on the prescribed set identifies all
cluster points. No sequential compactness or metrizability theorem is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped UniformConvergence

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem equicontinuousOn_locallyUniform_of_pointwise {E α : Type*}
    [UniformSpace E] {p : Filter α} {F : α → ℂ → E} {g : ℂ → E}
    {U : Set ℂ} (hU : IsOpen U) (hEq : EquicontinuousOn F U)
    (hpt : ∀ z ∈ U, Tendsto (fun n => F n z) p (nhds (g z))) :
    TendstoLocallyUniformlyOn F g p U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hEqK : Equicontinuous (fun n (z : K) => F n z) :=
    (equicontinuous_restrict_iff F).mpr (hEq.mono hKU)
  have hptK : Tendsto (fun n (z : K) => F n z) p (nhds (fun z : K => g z)) :=
    tendsto_pi_nhds.mpr (fun z => hpt z (hKU z.property))
  have hh := (hEqK.tendsto_uniformFun_iff_pi p (fun z : K => g z)).mpr hptK
  have hu : TendstoUniformly (fun n (z : K) => F n z) (fun z : K => g z) p :=
    UniformFun.tendsto_iff_tendstoUniformly.mp hh
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hu

def extendSubtypeFunction {E : Type*} [Zero E] (U : Set ℂ) (g : U → E) : ℂ → E :=
  by
    classical
    exact fun z => if hz : z ∈ U then g ⟨z,hz⟩ else 0

@[simp] theorem extendSubtypeFunction_apply {E : Type*} [Zero E]
    (U : Set ℂ) (g : U → E) (z : U) : extendSubtypeFunction U g z = g z := by
  simp [extendSubtypeFunction,z.property]

theorem holomorphic_cluster_from_pointwise {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set ℂ} (hU : IsOpen U) (F : ℕ → ℂ → E)
    (hF : ∀ n, DifferentiableOn ℂ (F n) U) (hEq : EquicontinuousOn F U)
    (g : U → E) (hg : MapClusterPt g atTop (fun n (z : U) => F n z)) :
    DifferentiableOn ℂ (extendSubtypeFunction U g) U ∧
    ∀ (A : Set ℂ) (L : ℂ → E), A ⊆ U →
      (∀ z ∈ A, Tendsto (fun n => F n z) atTop (nhds (L z))) →
      ∀ z ∈ A, extendSubtypeFunction U g z=L z := by
  obtain ⟨u,hu,hconv⟩ := mapClusterPt_iff_ultrafilter.mp hg
  have hpt (z : ℂ) (hz : z ∈ U) : Tendsto (fun n => F n z) u
      (nhds (extendSubtypeFunction U g z)) := by
    have hh := (continuous_apply (⟨z,hz⟩ : U)).tendsto g |>.comp hconv
    simpa only [extendSubtypeFunction,dif_pos hz] using! hh
  have hloc := equicontinuousOn_locallyUniform_of_pointwise hU hEq hpt
  refine ⟨hloc.differentiableOn (Eventually.of_forall hF) hU, ?_⟩
  intro A L hAU hlim z hz
  exact tendsto_nhds_unique (hpt z (hAU hz)) ((hlim z hz).mono_left hu)

theorem holomorphic_normal_family_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [ProperSpace E]
    {U A : Set ℂ} (hU : IsOpen U) (hAU : A ⊆ U)
    (F : ℕ → ℂ → E) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hEq : EquicontinuousOn F U) (B : U → ℝ)
    (hB : ∀ n (z : U), ‖F n z‖ ≤ B z) (L : ℂ → E)
    (hlim : ∀ z ∈ A, Tendsto (fun n => F n z) atTop (nhds (L z)))
    (hUnique : ∀ f g : ℂ → E, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
      (∀ z ∈ A, f z=g z) → EqOn f g U) :
    ∃ g : ℂ → E, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn F g atTop U ∧
      (∀ z ∈ A, g z=L z) := by
  let G : ℕ → U → E := fun n z => F n z
  let K : Set (U → E) := Set.pi Set.univ (fun z => Metric.closedBall 0 (B z))
  have hK : IsCompact K := isCompact_univ_pi (fun z => isCompact_closedBall 0 (B z))
  have hmem : ∀ᶠ n in atTop, G n ∈ K := by
    apply Eventually.of_forall
    intro n z hz
    simpa only [Metric.mem_closedBall,dist_zero_right] using! hB n z
  obtain ⟨g,hgK,hg⟩ := hK.exists_clusterPt
    (show map G atTop ≤ 𝓟 K from le_principal_iff.mpr hmem)
  have hgg : MapClusterPt g atTop G := hg
  obtain ⟨hga,hgL⟩ := holomorphic_cluster_from_pointwise hU F hF hEq g hgg
  have hGL := hgL A L hAU hlim
  have htend : Tendsto G atTop (nhds g) := by
    apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
    intro q hqK hq
    obtain ⟨hqa,hqL⟩ := holomorphic_cluster_from_pointwise hU F hF hEq q hq
    have hQL := hqL A L hAU hlim
    have he := hUnique (extendSubtypeFunction U q) (extendSubtypeFunction U g) hqa hga
      (fun z hz => (hQL z hz).trans (hGL z hz).symm)
    funext z
    simpa only [extendSubtypeFunction_apply] using he z.property
  refine ⟨extendSubtypeFunction U g,hga,?_,hGL⟩
  apply equicontinuousOn_locallyUniform_of_pointwise hU hEq
  intro z hz
  have hh := (continuous_apply (⟨z,hz⟩ : U)).tendsto g |>.comp htend
  simpa only [extendSubtypeFunction,dif_pos hz] using! hh

end EllipticLaw
