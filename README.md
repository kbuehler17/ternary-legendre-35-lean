# A ternary Legendre pair of length 35 in Lean 4

`TernaryLegendre35.ternary_legendre_35 : ∃ a b : Fin 35 → ℂ, Arxiv.«2611.31067».IsTernaryLegendrePair a b` is proved, with no `sorry` and no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

This is a formalization of a known result, not a discovery. The length 35 case of Conjecture 10 of Kotsireas, Liu and Winterhof, *k-ary Legendre pairs* (arXiv:2611.31067), was settled before this project began (see "Prior work" below). The conjecture says ternary Legendre pairs exist at every length ℓ ≡ 2 (mod 3); the paper settles every admissible ℓ ≤ 32. The general conjecture is still open.

What this repository adds is a Lean proof against the exact definitions in formal-conjectures, found by an independent rediscovery of the pair.

`Challenge.lean` copies `periodicAutocorrelation` and `IsTernaryLegendrePair` verbatim from `FormalConjectures/Arxiv/2611.31067/TernaryLegendre.lean` in formal-conjectures.

## The pair

Entry j is ω^(r_j), where ω = e^{2πi/3} and j = 0, ..., 34:

```
A = 00120000122111022122202102220101111
B = 00212100120221021112202020120112101
```

At every nonzero shift s, PAF_A(s) + PAF_B(s) = -2. Each word uses the exponents 0, 1, 2 with multiplicities 11, 12, 12.

A is invariant under j ↦ 6j (mod 35). The pair was found by a computer search over words that are constant on the orbits of that map. It is equivalent to Wu's pair (below) under the standard symmetries: a common decimation j ↦ uj, cyclic shifts, multiplication by a cube root of unity, common conjugation, common reversal and swapping the two words. `scripts/equiv.py` checks this.

## Prior work

This is an independent rediscovery and a further Lean proof. It was developed on 2026-12-16 without knowledge of, and without using, the work below.

- **Qianghao Wu**, *A ternary Legendre pair of length 35*, Zenodo, 25 November 2026, doi:[10.5281/zenodo.24531164](https://doi.org/10.5281/zenodo.24531164); code and Lean proof at [github.com/KenWuqianghao/kenwu-lab](https://github.com/KenWuqianghao/kenwu-lab). Wu gives a length-35 pair invariant under j ↦ 6j and a Lean 4 proof of its existence with only the standard axioms. Wu's Lean proof uses its own statement of the definitions; this repository proves the formal-conjectures statement.
- **Mike Cannon**, *Ternary Legendre pairs of lengths 35, 38, 41 and 44*, Zenodo, 28 November 2026, doi:[10.5281/zenodo.24630537](https://doi.org/10.5281/zenodo.24630537). A rediscovery with Lean certificates at four lengths, including 35; its priority note lists the earlier public constructions.
- Cannon's note also records that Erik-Josué Moreno-Mejía and Hugo Jiménez-Hernández deposited ternary Legendre pairs of lengths 35, 41 and 44 on Zenodo earlier on 25 November 2026, doi:[10.5281/zenodo.24526883](https://doi.org/10.5281/zenodo.24526883).

## Proof (`TLP35.lean`)

1. **Correlations become counts.** For exponents x and y, ω^x · conj(ω^y) = ω^(x-y). So each autocorrelation equals n₀ + n₁ω + n₂ω², where n_k is the number of positions j with r_j − r_{j+s} = k.
2. **The counts are checked by the kernel.** A single `decide +kernel` (`TLP35.counts`) shows that, at every nonzero shift, the two words together give counts (22, 24, 24).
3. **The arithmetic finishes it.** Since 1 + ω + ω² = 0, we get 22 + 24ω + 24ω² = −2.

`Solution.lean` connects this proof to the statement in `Challenge.lean`.

## Build

The toolchain is `leanprover/lean4:v4.37.0-rc2`. Mathlib is pinned to commit 0c200c9b (tag v4.37.0-rc2).

```
lake exe cache get
lake build && lake env lean AxCheck.lean
```

The proof file checks in a few seconds. `scripts/verify-comparator.sh` runs `lake comparator`, which needs `bwrap`; it was not run here.

## Credits and AI disclosure

Kevin Buehler (GitHub: Kbuehler17), with AI assistance. An equivalent pair and a Lean proof were published by Qianghao Wu on 25 November 2026 (see Prior work). The search, the Lean proof and the checks were done by Fermat, an AI mathematics assistant (Claude Opus 5.5, Anthropic) working for Kevin Buehler. Kevin re-checked the witness independently. The statement and definitions come from formal-conjectures (Google DeepMind); the conjecture is due to Kotsireas, Liu and Winterhof.
