# Lean 4 proof of Harborth's formula for complete tripartite graphs

This folder contains a formal proof of $\mathrm{cr}(K_{l,m,n})=H(l,m,n)$ for all natural numbers $l,m,n$, checked by Lean 4.33.1 with Mathlib `v4.33.1`. It belongs to the paper `paper_klmn.tex` ("the paper" below). References to the paper use its TeX labels.

## The theorems

All theorems are in [`Harborth/Main.lean`](Harborth/Main.lean), in the namespace `Harborth`. They hold for **all** natural numbers `l m n`, zero included. There is no hypothesis on the sizes.

| Theorem | Statement | Paper |
|---|---|---|
| `table_lower` | Every table with (B1) on $K_{l,m,n}$ has at least $H(l,m,n)$ crossings. | `thm:main`, last sentence |
| `crossing_number` | $H(l,m,n)$ is the least number of crossings of a drawing of $K_{l,m,n}$, and a drawing attains it. | `thm:main` |
| `crossing_number_good` | The same for good drawings. | `thm:main` |
| `rectilinear_crossing_number` | The same for straight-line drawings with the vertices in general position. | `cor:rect` |
| `odd_crossing_number` | $H(l,m,n)$ is the least number of pairs of independent edges with an odd number of crossings, over the drawings in which the edges cross at each common point. | `cor:iocr`, part 1 |
| `H_zero` | $H(0,m,n)=Z(m,n)=z(m)z(n)$. | |
| `bipartite_table_lower`, `bipartite_crossing_number`, `bipartite_crossing_number_good`, `bipartite_rectilinear_crossing_number`, `bipartite_odd_crossing_number` | The five statements for $K_{m,n}=K_{0,m,n}$ with the value $Z(m,n)$. | `cor:bip`, `cor:iocr`, part 2 |

Each minimum is stated with `IsLeast`: the value is attained, and it is a lower bound.

The definitions in these theorems are a little different from the paper (see below). [`Harborth/PaperClasses.lean`](Harborth/PaperClasses.lean) proves the same values in the exact classes of the paper: `crossing_number_transverse`, `crossing_number_good_transverse`, `crossing_number_straight` (three vertices may be on a line), and the three `bipartite_` versions.

## What to read by hand

Lean checks the deductions. A reader must check that the definitions say the correct thing. All definitions in the statements of `Main.lean` are in one file, [`Harborth/Statement.lean`](Harborth/Statement.lean). It imports only Mathlib and contains no proof. After it, read the statements in `Harborth/Main.lean`. For the exact classes of the paper, read also the short file `Harborth/PaperClasses.lean`. No other file is necessary for the meaning of the theorems.

Points to check in `Statement.lean`:

- `z`, `H`, `Z`: division of natural numbers rounds down, subtraction stops at zero, and `z 0 = 0`.
- `Vertex`, `Edge`, `ends`, `Independent`: the graph $K_{l,m,n}$. There is one edge for each pair of vertices in two different parts.
- `IsCycle`, `Table`, `Table.crossings`: tables with (B1) over the field with two elements (`def:table`).
- `Drawing`, `Drawing.meetings`, `Drawing.crossings`, `Drawing.Good` (`def:draw`).
- `det`, `line`, `Meet`, `GeneralPosition`, `straightCrossings`: straight-line drawings.
- `extend`, `around`, `CrossAt`, `Drawing.Transverse`, `Drawing.oddPairs`: crossings in the topological sense and the number of `def:iocr`.

Differences between these definitions and the paper:

- **Touching points.** In `def:draw` two edges cross transversally at each common point. A `Drawing` has no such condition: the edges are simple continuous arcs, they may touch, and `Drawing.crossings` counts each common point outside the vertices. Each drawing of the paper is a `Drawing` with the same number of crossings. So the lower bound of `crossing_number` includes that of the paper. The drawing that attains the minimum has straight edges that cross at each common point.
- **Crossings in `odd_crossing_number`.** `Drawing.Transverse` says that each common point of two edges outside the vertices is a crossing in a topological sense (`CrossAt`): near the point, a continuous injective map of a square sends the two axes to the two edges. In other words: local coordinates of the plane straighten both edges at once. The two coordinates are the parameters of the two edges, so speed and direction do not matter. No derivative is used. [`Harborth/CrossingTests.lean`](Harborth/CrossingTests.lean) tests the definition: a touching point never satisfies it, and an ordinary local chart that sends the two edges to the two axes always gives it. Edges with a common end may cross, and two edges may cross more than once.
- **Straight-line drawings.** `GeneralPosition` means that the points are distinct and no three of them are on a line. Three segments may have a common point; `straightCrossings` counts pairs of segments. A straight-line drawing in the sense of the paper can have three vertices on a line. It is a `Drawing`, so `crossing_number` gives its lower bound. The theorem for all straight-line drawings of the paper is `crossing_number_straight`.
- **Bipartite graphs.** $K_{m,n}$ is the graph $K_{0,m,n}$ of `Statement.lean`. There is no separate type.
- **Sizes.** The paper has $l,m,n\ge1$. The Lean theorems include empty parts.

## Paper and Lean

The formal proof uses the method of the paper: tables, the count, lifts, isotropic spaces and repeated division. It is not a translation line by line, and it does not check the text of the paper. The directories follow the sections of the paper. The correspondence is by subject. Only the statements in the third column were compared with the paper.

| Directory | Subject | Paper |
|---|---|---|
| `Harborth/Statement.lean` | definitions | `def:H`, `def:table`, `def:draw`, `def:iocr` |
| `Harborth/Main.lean` | the theorems | `thm:main`, `cor:rect`, `cor:bip`, `cor:iocr` |
| `Harborth/Drawings` | the table of a drawing | `lem:table` |
| `Harborth/UpperBound` | a straight-line drawing with $H(l,m,n)$ crossings | `prop:upper`, `cor:rect` |
| `Harborth/Tables` | tables over a field, permutations of the parts, bipartite tables, the lower bound for all sizes | `def:table`, `cor:bipeven`, `prop:model`, `sec:grid1` |
| `Harborth/Tools` | algebraic tools | `sec:tools` |
| `Harborth/Count` | the count: from three parts to one grid | `sec:count`, `prop:redfirst`, `prop:redpairs` |
| `Harborth/OneGrid` | systems, admissible spaces, the first and the second space | `sec:grid` to `sec:common` |
| `Harborth/EvenGrid` | injectivity for an even grid | `sec:even`, `prop:inj` |
| `Harborth/OddGrid` | injectivity for an odd grid | `sec:odd`, `prop:inj` |
| `Harborth/SmallSizes` | parts of size one, two and three | `sec:small` |

Two points differ from the paper.

- **From drawings to tables.** The paper reduces to polygonal arcs and uses second copies of the edges (`lem:table`). The formal proof works with continuous arcs. It defines the bits by transport of a square root along the boundary of the parameter square of two edges, with corrections at the corners for edges with a common end (`Harborth/Drawings`). For independent edges the bit is zero if the edges have no common point, and it is the parity of the number of common points if the edges cross at each of them. So the formal proof does not need polygonal arcs.
- **The parity classes.** The paper has one text with a parameter for the parity of the grid. The formal proof has separate files for an even grid (`Count/Even`, `OneGrid/EvenSpace`, `EvenGrid`), for an odd grid with an odd third part (`Count/Odd`, `OneGrid/OddSpace`, `OddGrid`) and for an odd grid with an even third part (`Count/Pairs`, `OneGrid/SecondSpace`). Some lemmas occur in two or three copies.

## Axioms

The proof uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide` and no added axiom. The end of `Harborth/Main.lean` prints the axioms of each theorem with `#print axioms`; this check covers all dependencies.

## Build

Install [elan](https://github.com/leanprover/elan). Then run in this folder:

```sh
lake exe cache get
lake build
```

The build needs several GB of disk space for Mathlib. On a machine with little memory set `LEAN_NUM_THREADS=2` first.

The library has 90 modules: `Statement.lean`, `Main.lean`, 86 modules of proofs, and `PaperClasses.lean` and `CrossingTests.lean`, on which no other module depends. The table shows the modules of proofs.

| Directory | Modules | Lines |
|---|---:|---:|
| `Drawings` | 5 | 793 |
| `UpperBound` | 6 | 1,747 |
| `Tables` | 5 | 1,572 |
| `Tools` | 6 | 3,113 |
| `Count` | 18 | 9,643 |
| `OneGrid` | 21 | 11,082 |
| `EvenGrid` | 8 | 5,440 |
| `OddGrid` | 7 | 5,491 |
| `SmallSizes` | 10 | 2,444 |

On 30 December 2026 a complete build of all modules from their sources, with only the compiled Mathlib packages reused, passed in 8 minutes with 8 threads (8797 Lake jobs with Mathlib).

## Limits

- No human expert has refereed the paper or this formal proof.
- Lean checks the proofs. It does not check that the definitions in `Statement.lean` express the intended notions. This is the task of the reader.
- The correspondence between the directories and the sections of the paper is by subject and was not checked lemma by lemma.
- The paper's remark on edges that cross themselves is not formalized. All arcs are simple.
- The module names inside the directories come from the development and are not the names of lemmas of the paper. Each module is a sequence of parts. The header of a module names its parts and its last or main result.
- A transversal crossing of the paper is a crossing in the sense of `CrossAt`. Lean proves this for two straight segments (`Straight.segment_cross`) and for each pair of edges that a local chart of the plane sends to the two axes (`CrossingTests.transverse_of_local_charts`). That such a chart exists at each topological crossing is a standard fact (Jordan and Schoenflies) and is not formalized here.
- The proofs do not use the condition `noTriple` of `Drawing`. It is part of the definition because the paper has it.

## Use of AI systems

The formal proof was written with AI systems: OpenAI GPT Astra, Google Gemini Neon and Anthropic Claude. The author takes responsibility for its content.
