# Finite inputs and sharp regularity thresholds for uniform ensemble controllability

[![Lean independent verification](https://github.com/h-lu/uniform-ensemble-controllability-regularity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/uniform-ensemble-controllability-regularity/actions/runs/52990435526)

**Formalization scope:** All four principal theorems A–D passed the hosted independent verification; see the [exact target configuration](formalization/comparator.json).

**Haibo Lu · Shanghai Institute of Technology**

[Read the 56-page paper](paper.pdf) · [Standalone LaTeX](paper.tex) · [Reproducibility package](artifacts/reproduction.zip) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25826097) · [Hexagon](https://hexagonmath.org/2612.13095v1)


[Lean source and instructions](formalization/README.md) · [Exact target configuration](formalization/comparator.json)

## Research problem

Can one common open-loop control steer a continuum of linear systems, indexed by a compact parameter space, arbitrarily close to any continuous target profile? For a prescribed continuous drift, how many input columns can suffice? How do parameter dimension and coefficient regularity constrain what is possible? The paper addresses these questions in the framework of [Dirr and Schönlein (2021)](https://arxiv.org/abs/1810.09117v2) and the multi-parameter questions discussed by Danhane, Lohéac and Jungers (2024).

## Principal results

- **Theorem A.** For a fixed continuous drift, a finite continuous input family exists if and only if the cardinalities of its spectral fibers are uniformly bounded. With total geometric multiplicity $D$ and maximal algebraic root multiplicity $a_*$, the least input width satisfies $D\le m_*(A)\le (1+\lfloor\log_2 a_*\rfloor)(D+1)$ when $D$ is finite.
- **Theorem B.** With pointwise diagonalizability and uniformly bounded spectral projections, the critical input width is determined by multiplicity, polynomial approximation on positive-level compact spectral sets, and the simultaneous real rank condition.
- **Theorem C.** When both coefficients can be chosen on a Euclidean compact parameter set with nonempty interior and dimension $k\ge 2$, the $C^{s,\alpha}$ existence threshold is precisely $k=2$, $m\ge s+2$ and even state dimension over the real field. No parity restriction is needed over the complex field.
- **Theorem D.** The paper establishes an exact minimum number of columns for polynomial-module approximation on a rectangle in the specified derivative and Sobolev norms.

The proof links finite-dimensional spectral evaluation, cyclicity of multiplication operators, polynomial approximation and sharp regularity obstructions. It does not give a complete local geometric criterion for every prescribed pair or a universal optimal input-width formula in the unbounded-projection case.

## Reproduction

The paper contains analytical proofs; the supplied finite symbolic checks are consistency tests, not an independent formal verification. From the repository root:

    cd reproduction
    sh build.sh --check
    python3 -B checks/algebra.py
    python3 -B checks/affected.py

The frozen internal three-stage review had no mandatory revisions. The disclosure has been standardized for this release, with all scientific statements unchanged; the paper has not undergone external peer review. The four principal theorems A–D now have exact Lean proofs passing local independent comparison and kernel checks. All four principal theorems passed the [hosted independent verification](https://github.com/h-lu/uniform-ensemble-controllability-regularity/actions/runs/52990435526) at commit `227ec8c` (Con-Ron: 67,116 declarations; NanoDa: accepted; no errors or warnings).

See [license and scope](PAPER-LICENSE.md).
