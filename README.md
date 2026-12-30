# The crossing number of complete tripartite graphs

**Author:** Thomas Schulze · **Version:** `1.0.0` (`2026-12-29`) · **Zenodo DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25761030.svg)](https://doi.org/10.5281/zenodo.25761030)  
[Read the paper (PDF, 78 pp.)](paper/paper_klmn.pdf) · Hexagon: [hexagon:2612.11402](https://hexagonmath.org/abs/2612.11402) · [LaTeX source](paper/paper_klmn.tex) · [Research program hub](https://github.com/schulzee/harborth-research)

> [!IMPORTANT]
> **Status.** The formula is **formally verified in Lean 4** for all sizes, see [`lean/`](lean/README.md). A complete build from scratch passed on 29 December 2026. The formal proof uses only the three standard axioms of Lean.
> The paper is an AI-assisted preprint. Two blind automated referees from different AI model families read the complete paper and accepted it; after that only comments, references and the closing statements changed. **No human mathematician has refereed the paper or the Lean definitions yet.** Independent human review is very welcome.

## Main result

Put $z(t)=\lfloor t/2\rfloor\lfloor (t-1)/2\rfloor$ and

$$H(l,m,n)=z(l)z(m)+z(l)z(n)+z(m)z(n)+z(l)\left\lfloor\frac{mn}{2}\right\rfloor+z(m)\left\lfloor\frac{ln}{2}\right\rfloor+z(n)\left\lfloor\frac{lm}{2}\right\rfloor.$$

In 1971 Harborth constructed drawings of $K_{l,m,n}$ with $H(l,m,n)$ crossings and conjectured that this number is the least possible. The paper gives a proof for all sizes.

**Theorem A.** For all $l,m,n\ge1$ every good drawing of $K_{l,m,n}$ has at least $H(l,m,n)$ crossings, and $\mathrm{cr}(K_{l,m,n})=H(l,m,n)$.

The paper also shows:

- the rectilinear crossing number has the same value (Corollary 13.1);
- the independent odd crossing number has the same value: in every drawing at least $H(l,m,n)$ pairs of disjoint edges cross an odd number of times (Corollary 13.4);
- as a by-product, another proof of the formula of Zarankiewicz for $K_{m,n}$, which was already proved in 2026 (Corollary 13.2).

## The proof in brief

1. A drawing gives a table of bits on pairs of edges. Two closed curves in the plane cross an even number of times, and this gives linear equations for the bits.
2. A rank argument over a field of characteristic two reduces the bound for three parts to an exact inequality for a complete bipartite graph with one more vertex.
3. The crossings of this graph carry an isotropic space of polynomials. A polynomial of this space that vanishes at all crossings is zero. This gives the inequality.

The proof is complete in the paper. It uses no computer calculation and no known crossing number. Section 1.2 explains the idea, and Section 14 works out a 3 × 3 example.

## The Lean proof

[`lean/Proofs/Full47Minimum.lean`](lean/Proofs/Full47Minimum.lean) states and proves

```lean
theorem crossing_number (l m n : ℕ) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) :
    cr l m n = z l * z m + z l * z n + z m * z n +
      z l * (m*n / 2) + z m * (l*n / 2) + z n * (l*m / 2)
```

and the same value for arbitrary drawings (`ordinary_minimum`). The rectilinear version is in [`Full47Theorems.lean`](lean/Proofs/Full47Theorems.lean). The [Lean README](lean/README.md) names the definitions that a reader should check by hand and explains the build. The formal proof uses the method of the paper, but it is not a translation line by line. The result on odd crossings (Corollary 13.4) and the bipartite formula (Corollary 13.2) are proved in the paper only.

## Files

- `paper/paper_klmn.pdf`, `paper/paper_klmn.tex`: the paper and its source. Build: `tectonic paper/paper_klmn.tex`.
- `checks/checks.py`: optional finite checks of formulas on small cases (Python 3.12, standard library, some seconds). No proof uses them. Run: `python3 checks/checks.py`.
- `lean/`: the formal proof, a Lean 4 project with 1827 modules.
- `SHA256SUMS`: checksums. Check with `shasum -a 256 -c SHA256SUMS`.

## Use of AI systems

The proofs and the formal proof were developed, written and checked with substantial use of AI systems: models of OpenAI (GPT Astra), Anthropic (Claude) and Google (Gemini Neon and Gemini Carbon). The author takes responsibility for the content.

## Earlier preprints

- [Part of size two](https://github.com/schulzee/harborth-k2mn), [doi:10.5281/zenodo.24972788](https://doi.org/10.5281/zenodo.24972788)
- [Parts of size three and four](https://github.com/schulzee/harborth-k3mn-k4mn), [doi:10.5281/zenodo.25142836](https://doi.org/10.5281/zenodo.25142836)
- [Parts of size five, six and seven](https://github.com/schulzee/harborth-k5mn-k6mn-k7mn), [doi:10.5281/zenodo.25621296](https://doi.org/10.5281/zenodo.25621296)

The present paper does not use them.

## License

CC BY 4.0 for the files in `paper/`, MIT for the code, the Lean proof and the repository metadata. See [LICENSE](LICENSE).
