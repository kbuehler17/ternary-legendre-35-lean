module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# A ternary Legendre pair of length 35

The definitions `periodicAutocorrelation` and `IsTernaryLegendrePair` are copied verbatim from
`FormalConjectures/Arxiv/2611.31067/TernaryLegendre.lean` in formal-conjectures (namespace
`Arxiv.«2611.31067»`). The statement is the length 35 instance of `ternary_legendre_conjecture`
(Kotsireas, Liu and Winterhof, arXiv:2611.31067, Conjecture 10). An equivalent pair and a Lean
proof were published earlier by Qianghao Wu (doi:10.5281/zenodo.24531164); this is an
independent formalization against the formal-conjectures definitions.
-/

namespace Arxiv.«2611.31067»

open scoped ComplexConjugate

/-- Periodic autocorrelation at shift $s$, with the shifted entry conjugated. -/
noncomputable def periodicAutocorrelation {ℓ : ℕ} (a : Fin ℓ → ℂ) (s : Fin ℓ) : ℂ :=
  ∑ j : Fin ℓ, a j * conj (a (j + s))

/-- A pair of words over the cube roots of unity satisfying the Legendre correlation condition.
As noted after equation (1), the condition extends to all nonzero shifts. -/
def IsTernaryLegendrePair {ℓ : ℕ} (a b : Fin ℓ → ℂ) : Prop :=
  2 ≤ ℓ ∧ (∀ j, a j ^ 3 = 1) ∧ (∀ j, b j ^ 3 = 1) ∧
    ∀ s : Fin ℓ, s.val ≠ 0 →
      periodicAutocorrelation a s + periodicAutocorrelation b s = -2

end Arxiv.«2611.31067»

/-- A ternary Legendre pair of length 35 exists. Stated outside the formal-conjectures namespace
because Palomar requires canonical Lean identifier components in declaration names. -/
theorem TernaryLegendre35.ternary_legendre_35 :
    ∃ a b : Fin 35 → ℂ, Arxiv.«2611.31067».IsTernaryLegendrePair a b := by
  sorry
