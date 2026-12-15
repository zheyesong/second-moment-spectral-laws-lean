module

public import EllipticLaw.Appendix.UniformSequenceSelection
public import EllipticLaw.Section3

/-! # Uniform asymptotic lower bounds from all eventually admissible selections -/

@[expose] public section
noncomputable section
open Filter

namespace EllipticLaw

set_option backward.isDefEq.respectTransparency false

theorem uniform_asymptoticLower_of_every_selection {K : ℕ → Type*} [∀ n, Inhabited (K n)]
    (A : (n : ℕ) → Set (K n)) (f : (n : ℕ) → K n → ℝ) (u : ℝ)
    (hA : ∀ᶠ n in atTop, (A n).Nonempty)
    (hlim : ∀ k : (n : ℕ) → K n, (∀ᶠ n in atTop, k n ∈ A n) →
      AsymptoticLower (fun n => f n (k n)) u) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ A n, u-ε ≤ f n k := by
  classical
  intro ε hε
  let k : (n : ℕ) → K n := fun n =>
    if hb : ∃ j ∈ A n, f n j < u-ε then hb.choose
    else if ha : (A n).Nonempty then ha.choose else default
  have hk : ∀ᶠ n in atTop, k n ∈ A n := by
    filter_upwards [hA] with n hn
    dsimp only [k]
    split_ifs with hb
    · exact hb.choose_spec.1
    · exact hn.choose_spec
  filter_upwards [hlim k hk ε hε] with n hn j hj
  by_contra hbad
  have hb : ∃ j ∈ A n, f n j < u-ε := ⟨j,hj,lt_of_not_ge hbad⟩
  have hsel : f n (k n) < u-ε := by
    dsimp only [k]
    rw [dite_eq_left hb]
    exact hb.choose_spec.2
  linarith

end EllipticLaw
