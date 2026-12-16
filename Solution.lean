module

public import TLP35

public section

/-!
# Proved solution

Links the proof in `TLP35` (an explicit pair, checked by `decide +kernel` on difference counts)
to the statement in `Challenge.lean`.
-/

theorem Arxiv.«2611.31067».ternary_legendre_35 :
    ∃ a b : Fin 35 → ℂ, Arxiv.«2611.31067».IsTernaryLegendrePair a b :=
  Arxiv.«2611.31067».ternary_legendre_35_witness
