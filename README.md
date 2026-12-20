# Partial Lean formalization: the third Brauer–Thrall conjecture over arbitrary fields

This repository contains the Lean 4 files described in the appendix
"Scope of verification" of the accompanying paper (December 2026), which
proves that a finite-dimensional algebra of infinite representation type
over an arbitrary field has |k|^κ isomorphism classes of indecomposable
modules in every infinite dimension κ. Theorem numbers below refer to
that paper.

**The formalization is partial.** It does not verify the paper as written.
It follows an earlier version of the proof of Theorem A.

## What is proved

Unqualified names lie in the namespace `BrauerThrall.BT3`.

- `general_perfect`: Theorem A (for left and right modules, every infinite
  dimension κ, exactly |k|^κ isomorphism classes of indecomposables) over
  every perfect field k.
- `general_of_walk`, `general_of_sepClosed_layers`,
  `general_of_imperfect_layers`: Theorem A over every field, **under
  hypotheses that are not proved in Lean**.
- `Split.maximum`, `Double.maximum_of_quotient`: the count for two special
  classes of algebras over every field.
- `of_layer`, `parameterStep`, `closed_layer`, `Descent.infinite`:
  intermediate steps.

Theorems B, C and D of the paper and the other numbered results are not
formalized. The appendix of the paper gives the exact correspondence.

## Axioms

Lean reports no `sorryAx`. Besides `propext`, `Classical.choice` and
`Quot.sound`, the theorems above depend on three axioms, each stating a
consequence of a published theorem. Their proofs are outside what Lean
checked.

- `Literature.bt2_closed`: Bongartz, Theorem 6(i).
- `Triple.Literature.corner_five`: Corner, p. 56, Proposition.
- `FinitePart.Literature.wide_projectives`: Demonet–Iyama–Jasso,
  Theorem 4.2, with Buan–Marsh, Theorem 0.1.

## Build

Lean 4.36.0 and Mathlib v4.36.0 (commit `fc4f59e5`, see `lake-manifest.json`).

```sh
lake exe cache get
lake build
```

Building `Check.lean` prints the axioms of each theorem listed above.

The files `BrauerThrall/BT3*.lean` were obtained from the files checked on
December 12, 2026 in an internal repository by renaming the top-level
namespace and module prefix `LiftingProblem` to `BrauerThrall`; nothing
else was changed. This version was built, and the axioms of the theorems
above were reported, on December 20, 2026.
