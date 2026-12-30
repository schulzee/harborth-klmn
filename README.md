# The crossing number of complete tripartite graphs

**Author:** Thomas Schulze · **Version:** `1.1.0` (`2026-12-30`) · **Zenodo DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25761030.svg)](https://doi.org/10.5281/zenodo.25761030)  
[Read the paper (PDF, 83 pp.)](paper/paper_klmn.pdf) · Hexagon: [hexagon:2612.11402](https://hexagonmath.org/abs/2612.11402) · [LaTeX source](paper/paper_klmn.tex) · [Research program hub](https://github.com/schulzee/harborth-research)

> [!IMPORTANT]
> **Status.** The main results are **formally verified in Lean 4** for all sizes, see [`lean/`](lean/README.md): the crossing number, the rectilinear and the independent odd crossing number, and the bipartite case. The formal proof uses only the three standard axioms of Lean.
> The paper is an AI-assisted preprint. Two blind automated referees from different AI model families read the complete version 1.1.0 and accepted it; after that only small repairs of explanations, references and the closing statements were made, and no proof changed. **No human mathematician has refereed the paper or the Lean definitions yet.** Independent human review is very welcome.

## Main result

Put $z(t)=\lfloor t/2\rfloor\lfloor (t-1)/2\rfloor$ and

$$H(l,m,n)=z(l)z(m)+z(l)z(n)+z(m)z(n)+z(l)\left\lfloor\frac{mn}{2}\right\rfloor+z(m)\left\lfloor\frac{ln}{2}\right\rfloor+z(n)\left\lfloor\frac{lm}{2}\right\rfloor.$$

In 1971 Harborth constructed drawings of $K_{l,m,n}$ with $H(l,m,n)$ crossings and conjectured that this number is the least possible. The paper gives a proof for all sizes.

**Theorem A.** For all $l,m,n\ge1$ every good drawing of $K_{l,m,n}$ has at least $H(l,m,n)$ crossings, and $\mathrm{cr}(K_{l,m,n})=H(l,m,n)$.

The paper also shows:

- the rectilinear crossing number has the same value (Corollary 14.1);
- the independent odd crossing number has the same value: in every drawing at least $H(l,m,n)$ pairs of disjoint edges cross an odd number of times (Corollary 14.3);
- as a by-product, a proof of the formula of Zarankiewicz for $K_{m,n}$, which was already proved by OpenAI in 2026 (Corollary 4.14);
- together with inequalities of Yang, Lu, Chen and Yang (arXiv:2201.09465), Harborth's formula for $K_{1,1,m,n}$ (Corollary 14.4).

**Methods of others.** Several tools of the proof are versions of arguments of OpenAI (the crossing numbers of complete and of complete bipartite graphs, 2026) and of Schaefer and Štefankovič (arXiv:2611.21516). Section 1.3 of the paper says exactly what is taken from them and what is new. Version 1.0.0 did not say this clearly.

## The proof in brief

1. A drawing gives a table of bits on pairs of edges. Two closed curves in the plane cross an even number of times, and this gives linear equations for the bits.
2. A rank argument over a field of characteristic two reduces the bound for three parts to an exact inequality for a complete bipartite graph with one more vertex.
3. The crossings of this graph carry an isotropic space of polynomials. A polynomial of this space that vanishes at all crossings is zero. This gives the inequality.

The proof is complete in the paper. It uses no computer calculation and no known crossing number. Section 1.2 explains the idea, Section 4 proves the bipartite case in a few pages as a model, and Section 15 works out a 3 × 3 example.

## The Lean proof

A reader needs only three short files. [`Statement.lean`](lean/Harborth/Statement.lean) has the definitions (161 lines, only Mathlib). [`Main.lean`](lean/Harborth/Main.lean) has all theorems, for example

```lean
theorem crossing_number (l m n : ℕ) :
    IsLeast (Set.range (@Drawing.crossings l m n)) (H l m n)

theorem odd_crossing_number (l m n : ℕ) :
    IsLeast {k | ∃ D : Drawing l m n, D.Transverse ∧ D.oddPairs = k} (H l m n)
```

A `Drawing` has arbitrary continuous simple arcs. The theorems hold for all natural numbers, also for empty parts; $K_{0,m,n}$ is the bipartite graph. [`PaperClasses.lean`](lean/Harborth/PaperClasses.lean) states the results also in the exact classes of drawings of the paper. The [Lean README](lean/README.md) lists the points to check by hand, the relation to the paper and the build. The formal proof uses the method of the paper, but it is not a translation line by line. Corollary 14.4 is not part of it.

## Files

- `paper/paper_klmn.pdf`, `paper/paper_klmn.tex`: the paper and its source. Build: `tectonic paper/paper_klmn.tex`.
- `checks/checks.py`: optional finite checks of formulas on small cases (Python 3.12, standard library, some seconds). No proof uses them. Run: `python3 checks/checks.py`.
- `lean/`: the formal proof, a Lean 4 project with 90 modules (version 1.0.0 had 1827).
- `SHA256SUMS`: checksums. Check with `shasum -a 256 -c SHA256SUMS`.

## Changes in version 1.1.0

- Paper: exact credit for methods, more complete literature, a model case at the start, one common argument for even and odd grids where possible, and several shorter proofs. The theorems are the same; Corollary 14.4 is an addition.
- Lean: the result on odd crossings for all continuous drawings, the bound for all tables, one method for all sizes, one file with all definitions, and less than a quarter of the code.

## Use of AI systems

The proofs and the formal proof were developed, written and checked with substantial use of AI systems: models of OpenAI (GPT Astra), Anthropic (Claude) and Google (Gemini Neon and Gemini Carbon). The author takes responsibility for the content.

## Earlier preprints

- [Part of size two](https://github.com/schulzee/harborth-k2mn), [doi:10.5281/zenodo.24972788](https://doi.org/10.5281/zenodo.24972788)
- [Parts of size three and four](https://github.com/schulzee/harborth-k3mn-k4mn), [doi:10.5281/zenodo.25142836](https://doi.org/10.5281/zenodo.25142836)
- [Parts of size five, six and seven](https://github.com/schulzee/harborth-k5mn-k6mn-k7mn), [doi:10.5281/zenodo.25621296](https://doi.org/10.5281/zenodo.25621296)

The present paper does not use them.

## License

CC BY 4.0 for the files in `paper/`, MIT for the code, the Lean proof and the repository metadata. See [LICENSE](LICENSE).
