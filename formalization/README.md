# Lean 4 formalization

All four principal theorems A–D of the [paper](../paper.pdf) are stated independently in [Challenge.lean](Challenge.lean) and proved in [Solution.lean](Solution.lean). The [comparison configuration](comparator.json) checks these exact targets:

- `Ensemble.theoremA`: existence and bounds for finite continuous input families for a fixed continuous drift.
- `Ensemble.theoremB`: critical input width for pointwise diagonalizable drifts with uniformly bounded spectral projections.
- `Ensemble.theoremC`: the sharp Euclidean parameter dimension and regularity thresholds.
- `Ensemble.theoremD`: optimal input column count for classical derivative and Sobolev polynomial-module approximation on rectangles.

The mathematical hypotheses, quantifiers and conclusion clauses are those of the independently audited statements. These four proofs do not assert a complete general classification outside the hypotheses of the paper. The Challenge intentionally contains four placeholders; the Solution has no sorry and uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

With Lean 4.36.0 and the pinned Mathlib dependency:

```sh
lake build Challenge Solution
lake env leanchecker --fresh Solution
```

The exact source passed an independent clean build (7,215 jobs), protected local comparison, a second comparison on saved exports, LeanChecker, Con-Ron and NanoDa. The original local namespace-creation failure is distinct from successful protected host comparison. The hosted workflow independently checks the published source; a pending workflow is not a verified official result.

## Source and licensing

Original Lean code: Apache-2.0. The original paper remains CC BY 4.0. Incorporated third-party source retains its respective Apache-2.0 licenses and credits:

- [FixedPoint](FixedPoint/README.md)
- [SeveralComplexVariables](SeveralComplexVariables/README.md)
- [OpenAIPoles](OpenAIPoles/README.md)
- [TestCalculus](TestCalculus/README.md)
