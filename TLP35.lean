module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# A ternary Legendre pair of length 35

Definitions copied from formal-conjectures `FormalConjectures/Arxiv/2611.31067/TernaryLegendre.lean`
(namespace `Arxiv.«2611.31067»`). We prove the length-35 instance of `ternary_legendre_conjecture`.

Method: entries are `ω ^ r j` with `r : Fin 35 → ZMod 3`. Then
`a j * conj (a (j + s)) = ω ^ (r j - r (j + s))`, so each autocorrelation is
`n₀ + n₁ ω + n₂ ω²` with `nₖ` the number of `j` with `r j - r (j+s) = k`. A kernel `decide`
shows the combined counts of the two words are `(22, 24, 24)` at every nonzero shift, and
`22 + 24 ω + 24 ω² = -2` since `1 + ω + ω² = 0`.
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

namespace TLP35

/-- Exponent word of `A`. -/
def rA : Fin 35 → ZMod 3 :=
  ![0,0,1,2,0,0,0,0,1,2,2,1,1,1,0,2,2,1,2,2,2,0,2,1,0,2,2,2,0,1,0,1,1,1,1]

/-- Exponent word of `B`. -/
def rB : Fin 35 → ZMod 3 :=
  ![0,0,2,1,2,1,0,0,1,2,0,2,2,1,0,2,1,1,1,2,2,0,2,0,2,0,1,2,0,1,1,2,1,0,1]

/-- Number of `j` with `r j - r (j + s) = k`. -/
def cnt (r : Fin 35 → ZMod 3) (s : Fin 35) (k : ZMod 3) : ℕ :=
  (Finset.univ.filter (fun j : Fin 35 => r j - r (j + s) = k)).card

/-- The finite check: combined difference counts `(22, 24, 24)` at every nonzero shift. -/
theorem counts : ∀ s : Fin 35, s.val ≠ 0 →
    cnt rA s 0 + cnt rB s 0 = 22 ∧ cnt rA s 1 + cnt rB s 1 = 24 ∧
      cnt rA s 2 + cnt rB s 2 = 24 := by
  decide +kernel

/-- A primitive cube root of unity. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

theorem ω_cube : ω ^ 3 = 1 := hω.pow_eq_one

theorem ω_sum : 1 + ω + ω ^ 2 = 0 := by
  simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)

theorem ω_conj : conj ω = ω ^ 2 := by
  rw [← Complex.inv_eq_conj (hω.norm'_eq_one (by decide))]
  apply inv_eq_of_mul_eq_one_right
  exact (pow_succ' ω 2).symm.trans hω.pow_eq_one

theorem ω_pow_mod (m : ℕ) : ω ^ m = ω ^ (m % 3) := by
  conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul, ω_cube, one_pow, mul_one]

/-- The entry map `k ↦ ω ^ k` on `ZMod 3`. -/
noncomputable def f (k : ZMod 3) : ℂ := ω ^ k.val

theorem f_mul_conj (x y : ZMod 3) : f x * conj (f y) = f (x - y) := by
  unfold f
  rw [map_pow, ω_conj, ← pow_mul, ← pow_add, ω_pow_mod]
  congr 1
  fin_cases x <;> fin_cases y <;> rfl

theorem f_cube (k : ZMod 3) : f k ^ 3 = 1 := by
  unfold f
  rw [← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]

theorem sum_f (g : Fin 35 → ZMod 3) :
    ∑ j, f (g j) = ∑ k : ZMod 3, ((Finset.univ.filter (fun j => g j = k)).card : ℂ) * f k := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun j => f (g j))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const,
    nsmul_eq_mul]

theorem paf_eq (r : Fin 35 → ZMod 3) (s : Fin 35) :
    periodicAutocorrelation (fun j => f (r j)) s =
      ∑ k : ZMod 3, (cnt r s k : ℂ) * f k := by
  unfold periodicAutocorrelation
  simp_rw [f_mul_conj]
  exact sum_f (fun j => r j - r (j + s))

theorem f0 : f 0 = 1 := by simp [f]
theorem f1 : f 1 = ω := by simp [f, ZMod.val_one]
theorem f2 : f 2 = ω ^ 2 := by unfold f; rfl

theorem isPair : IsTernaryLegendrePair (fun j => f (rA j)) (fun j => f (rB j)) := by
  refine ⟨by decide, fun j => f_cube _, fun j => f_cube _, fun s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := counts s hs
  have h3 : ∀ g : ZMod 3 → ℂ, ∑ k, g k = g 0 + g 1 + g 2 := fun g => Fin.sum_univ_three g
  rw [paf_eq, paf_eq, h3, h3]
  have e0 : (cnt rA s 0 : ℂ) + cnt rB s 0 = 22 := by exact_mod_cast h0
  have e1 : (cnt rA s 1 : ℂ) + cnt rB s 1 = 24 := by exact_mod_cast h1
  have e2 : (cnt rA s 2 : ℂ) + cnt rB s 2 = 24 := by exact_mod_cast h2
  rw [f0, f1, f2]
  linear_combination e0 + ω * e1 + ω ^ 2 * e2 + 24 * ω_sum

end TLP35

/-- The length 35 instance of `ternary_legendre_conjecture` (35 % 3 = 2). -/
theorem ternary_legendre_35_witness : ∃ a b : Fin 35 → ℂ, IsTernaryLegendrePair a b :=
  ⟨_, _, TLP35.isPair⟩

end Arxiv.«2611.31067»
