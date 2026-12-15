module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Uniformity on varying families from convergence of every selection -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_real_limit_of_every_selection {K : ℕ → Type*} [∀ n, Inhabited (K n)]
    (A : (n : ℕ) → Set (K n)) (f : (n : ℕ) → K n → ℝ) (u : ℝ)
    (hA : ∀ᶠ n in atTop, (A n).Nonempty)
    (hlim : ∀ k : (n : ℕ) → K n, (∀ᶠ n in atTop, k n ∈ A n) →
      Tendsto (fun n => f n (k n)) atTop (nhds u)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ A n, |f n k - u| < ε := by
  classical
  intro ε hε
  let k : (n : ℕ) → K n := fun n =>
    if hb : ∃ j ∈ A n, ε ≤ |f n j - u| then hb.choose
    else if ha : (A n).Nonempty then ha.choose else default
  have hk : ∀ᶠ n in atTop, k n ∈ A n := by
    filter_upwards [hA] with n hn
    dsimp only [k]
    split_ifs with hb
    · exact hb.choose_spec.1
    · exact hn.choose_spec
  have hh := hlim k hk
  filter_upwards [(Metric.tendsto_nhds.mp hh) ε hε] with n hn j hj
  have hn' : |f n (k n) - u| < ε := by simpa only [Real.dist_eq] using! hn
  by_contra hbad
  have hb : ∃ j ∈ A n, ε ≤ |f n j - u| := ⟨j, hj, le_of_not_gt hbad⟩
  have hsel : ε ≤ |f n (k n) - u| := by
    dsimp only [k]
    rw [dite_eq_left hb]
    exact hb.choose_spec.2
  linarith

end EllipticLaw
