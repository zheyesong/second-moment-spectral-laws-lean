module

public import EllipticLaw.Section4.MixtureRowEntropy
public import EllipticLaw.Section4.ConditionalSupport
public import EllipticLaw.Section4.RevealInformationCost

/-! # The conditional row relative entropy estimate in (4.31) -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace EllipticLaw.Section4

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem gibbs_reveal_rowRelativeEntropy_upper (A : Profile ι) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, 0 < rowVarianceSum A i) (hZ : 0 < Matrix.permanent A)
    (bits : ι → Equiv.Perm ι → Bool) (m : ℕ) (hm : 0 < m) :
    randomRevealAverage (permutationGibbsLaw A hA hZ) bits m hm
      (fun Q => rowRelativeEntropySum A hA hrow Q) ≤
        (∑ i, Real.log (rowVarianceSum A i)) - Real.log (Matrix.permanent A) + m * Real.log 2 := by
  let P := permutationGibbsLaw A hA hZ
  let ρ := randomRevealLaw P bits m hm
  let K := randomRevealPosterior P bits m
  have hP : ρ.bind K = P := by
    have hh := randomRevealJoint_original_marginal P bits m hm
    rwa [randomRevealJoint, FiniteLaw.compProd_map_snd] at hh
  have hs : ∀ r i j, A i j = 0 → edgeMarginal (K r) i j = 0 :=
    fun r i j hij => randomRevealPosterior_gibbs_edge_zero A hA hZ bits m r i j hij
  have hc : P.entropy - ∑ r, ρ.mass r * (K r).entropy ≤ m * Real.log 2 :=
    randomReveal_information_cost P bits m hm
  exact gibbs_mixture_rowRelativeEntropy_upper A hA hrow hZ ρ K hP hs hc

end EllipticLaw.Section4
