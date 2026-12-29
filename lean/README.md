# Lean 4 proof of Harborth's formula

This folder contains a formal proof of $\mathrm{cr}(K_{l,m,n})=H(l,m,n)$ for all $l,m,n\ge1$, checked by Lean 4.33.1 with Mathlib `v4.33.1`.

## The theorems

The main statements are in [`Full47Minimum.lean`](Proofs/Full47Minimum.lean) and [`Full47Theorems.lean`](Proofs/Full47Theorems.lean). Their only hypotheses are `0 < l`, `0 < m` and `0 < n`.

| Theorem in `Harborth.Full47` | Meaning |
|---|---|
| `crossing_number` | The least number of crossings of a good drawing is the six-term formula, written out. |
| `ordinary_minimum` | $H(l,m,n)$ is the least cost of an arbitrary drawing in the model below, and some drawing attains it. |
| `lower` | Every such drawing has cost at least $H(l,m,n)$. |
| `rectilinear` | The least number of crossings of a straight-line drawing in general position is $H(l,m,n)$. |

The result on odd crossings (Corollary 13.4 of the paper) and the bipartite formula are not stated here for all sizes.

## What to read by hand

Lean checks the deductions. A reader must check that the definitions say the correct thing. They are short:

- [`HarborthCore.lean`](Proofs/HarborthCore.lean): `z` and `H`.
- [`Upper.lean`](Proofs/Upper.lean), [`UpperEdges.lean`](Proofs/UpperEdges.lean): vertices, edges and points of the plane.
- [`TripArc.lean`](Proofs/TripArc.lean): good drawings with continuous simple arcs, and `cr`.
- [`Published567Ordinary.lean`](Proofs/Published567Ordinary.lean): arbitrary drawings. Two edges may meet finitely often, also edges with a common end. Every meeting outside the vertices is counted, touching points included. No three edges meet in one point outside the vertices.
- [`UpperReal.lean`](Proofs/UpperReal.lean): straight-line drawings.

## Axioms

The proof uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide` and no added axiom. [`Full47FinalAudit.lean`](Proofs/Full47FinalAudit.lean) checks this for every theorem of the 635 modules of the main development; the build stops if the check fails. For the main theorems the check covers all dependencies.

## Build

Install [elan](https://github.com/leanprover/elan). Then run in this folder:

```sh
lake exe cache get
lake build
```

On 29 December 2026 a complete build from scratch, with only the Mathlib cache reused, passed for all 1827 modules in 27 minutes on 10 threads.

The build needs several GB of disk space for Mathlib. On a machine with little memory set `LEAN_NUM_THREADS=2` first.

## Relation to the paper

The formal proof follows the same method as the paper (tables of bits, the count, lifts, isotropic spaces, repeated division), with separate proofs for the parity classes. For three even parts, and for a smallest part of size at most seven, it uses other proofs. It is not a translation of the paper line by line, and it does not check the text of the paper. Some of the 1827 modules come from earlier work and contain statements that the main theorems do not need.

The formal proof was written with AI systems (OpenAI GPT Astra).
