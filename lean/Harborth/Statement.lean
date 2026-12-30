import Mathlib.Topology.UnitInterval
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The statement: all definitions that a reader must check
Harborth's number, the graph `K_{l,m,n}`, tables with (B1), drawings, straight-line drawings and
topological crossings (paper: `def:H`, `def:table`, `def:draw`, `cor:rect`, `def:iocr`).
This file imports only Mathlib and contains no proof. The theorems are in `Harborth/Main.lean`.
-/
namespace Harborth
open scoped Classical
noncomputable section

/-! ## Harborth's number -/

/-- `z(k) = ⌊k/2⌋ ⌊(k-1)/2⌋`. Subtraction of natural numbers stops at zero, so `z 0 = 0`. -/
def z (k : ℕ) : ℕ := (k / 2) * ((k - 1) / 2)

/-- Zarankiewicz's number `Z(m,n) = z(m) z(n)`. -/
def Z (m n : ℕ) : ℕ := z m * z n

/-- Harborth's number `H(l,m,n)`. Division of natural numbers rounds down. -/
def H (l m n : ℕ) : ℕ :=
  z l * z m + z l * z n + z m * z n +
  z l * (m * n / 2) + z m * (l * n / 2) + z n * (l * m / 2)

/-! ## The complete tripartite graph `K_{l,m,n}` -/

/-- The plane. -/
abbrev Point := ℝ × ℝ

/-- The vertices: three parts with `l`, `m` and `n` elements. -/
abbrev Vertex (l m n : ℕ) := Fin l ⊕ Fin m ⊕ Fin n

/-- The edges: one for each pair of vertices in two different parts. -/
abbrev Edge (l m n : ℕ) := (Fin l × Fin m) ⊕ (Fin m × Fin n) ⊕ (Fin n × Fin l)

variable {l m n : ℕ}

/-- The two ends of an edge. Their order is a convention and has no meaning. -/
def ends : Edge l m n → Vertex l m n × Vertex l m n
  | .inl (i,j) => (.inl i,.inr (.inl j))
  | .inr (.inl (j,k)) => (.inr (.inl j),.inr (.inr k))
  | .inr (.inr (k,i)) => (.inr (.inr k),.inl i)

/-- Two edges are independent (disjoint) if they have no common end. -/
def Independent (e d : Edge l m n) : Prop :=
  (ends e).1 ≠ (ends d).1 ∧ (ends e).1 ≠ (ends d).2 ∧
  (ends e).2 ≠ (ends d).1 ∧ (ends e).2 ≠ (ends d).2

/-! ## Tables with (B1) -/

/-- A chain of edges over the field with two elements is a cycle if its boundary is zero:
at each vertex the sum of the coefficients of the edges at this vertex is zero. -/
def IsCycle (x : Edge l m n → ZMod 2) : Prop :=
  ∀ v, (∑ e, if (ends e).1 = v then x e else 0) + (∑ e, if (ends e).2 = v then x e else 0) = 0

/-- A table on `K_{l,m,n}` that satisfies (B1): a bit for each ordered pair of edges, equal to one
on the diagonal, with sum one for two different edges with a common end, symmetric for independent
edges, and with value zero on each pair of cycles. -/
structure Table (l m n : ℕ) where
  bit : Edge l m n → Edge l m n → ZMod 2
  diag : ∀ e, bit e e = 1
  adj : ∀ e d, e ≠ d → ¬ Independent e d → bit e d + bit d e = 1
  symm : ∀ e d, Independent e d → bit e d = bit d e
  cycles : ∀ x y, IsCycle x → IsCycle y → ∑ e, ∑ d, x e * y d * bit e d = 0

/-- The number of crossings of a table: the unordered pairs of independent edges with bit one.
The sum runs over ordered pairs, so it is divided by two. -/
def Table.crossings (B : Table l m n) : ℕ :=
  (∑ e, ∑ d, if Independent e d ∧ B.bit e d = 1 then 1 else 0) / 2

/-! ## Drawings -/

/-- A drawing of `K_{l,m,n}`: distinct points for the vertices and, for each edge, a simple
continuous arc between its ends that contains no other vertex. Two different edges have finitely
many common points, and no point outside the vertices is on three edges. Two edges may meet
more than once, edges with a common end may meet, and edges may touch without crossing. -/
structure Drawing (l m n : ℕ) where
  pos : Vertex l m n → Point
  inj : Function.Injective pos
  arc : Edge l m n → unitInterval → Point
  cont : ∀ e, Continuous (arc e)
  simple : ∀ e, Function.Injective (arc e)
  start : ∀ e, arc e 0 = pos (ends e).1
  finish : ∀ e, arc e 1 = pos (ends e).2
  noVertex : ∀ e v, v ≠ (ends e).1 → v ≠ (ends e).2 → pos v ∉ Set.range (arc e)
  finite : ∀ e d, e ≠ d → (Set.range (arc e) ∩ Set.range (arc d)).Finite
  noTriple : ∀ e d g, e ≠ d → d ≠ g → e ≠ g →
    ∀ z, z ∉ Set.range pos → z ∈ Set.range (arc e) → z ∈ Set.range (arc d) →
      z ∉ Set.range (arc g)

/-- The common points of two edges outside the vertices. -/
def Drawing.meetings (D : Drawing l m n) (e d : Edge l m n) : Set Point :=
  (Set.range (D.arc e) ∩ Set.range (D.arc d)) \ Set.range D.pos

/-- The number of crossings of a drawing: all common points outside the vertices, for each
unordered pair of different edges. Points where two edges only touch are counted too. -/
def Drawing.crossings (D : Drawing l m n) : ℕ :=
  (∑ e, ∑ d, if e = d then 0 else (D.meetings e d).ncard) / 2

/-- A good drawing: two edges with a common end meet only there, and two independent edges
have at most one common point. -/
def Drawing.Good (D : Drawing l m n) : Prop :=
  (∀ e d, e ≠ d → ¬ Independent e d → D.meetings e d = ∅) ∧
  (∀ e d, Independent e d → (D.meetings e d).Subsingleton)

/-! ## Straight-line drawings -/

/-- Twice the signed area of the triangle `p q r`. It is zero if the points are on one line. -/
def det (p q r : Point) : ℝ := (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

/-- The point with parameter `t` on the line through `p` and `q`. -/
def line (p q : Point) (t : ℝ) : Point := ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

/-- The open segments `pq` and `rs` have a common point. -/
def Meet (p q r s : Point) : Prop :=
  ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ line p q t = line r s u

/-- Vertices in general position: distinct points, no three of them on one line. -/
def GeneralPosition (f : Vertex l m n → Point) : Prop :=
  Function.Injective f ∧ ∀ i : Fin 3 ↪ Vertex l m n, det (f (i 0)) (f (i 1)) (f (i 2)) ≠ 0

/-- The number of crossings of the straight-line drawing with the vertices at `f`: the unordered
pairs of independent edges whose segments have a common point. -/
def straightCrossings (f : Vertex l m n → Point) : ℕ :=
  (∑ e : Edge l m n, ∑ d : Edge l m n,
    if Independent e d ∧ Meet (f (ends e).1) (f (ends e).2) (f (ends d).1) (f (ends d).2)
    then 1 else 0) / 2

/-! ## Topological crossings and pairs that cross an odd number of times -/

/-- An arc with parameters in `[0,1]`, continued by its end values to all real parameters. -/
def extend (f : unitInterval → Point) (x : ℝ) : Point := f (Set.projIcc 0 1 zero_le_one x)

/-- The interval `[s-r, s+r]`. -/
def around (s r : ℝ) : Set ℝ := Set.Icc (s-r) (s+r)

/-- The curves `f` and `g` cross at the parameters `s` and `t`: a continuous map `h` of the plane
is injective on a square around `(s,t)`, and near `s` and `t` the curves are the images of the two
axes of this square. A point where two curves touch from one side does not satisfy this. -/
def CrossAt (f g : ℝ → Point) (s t : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ h : Point → Point, Continuous h ∧
    Set.InjOn h (around s r ×ˢ around t r) ∧
    (∀ x ∈ around s r, h (x,t) = f x) ∧ (∀ y ∈ around t r, h (s,y) = g y)

/-- All common points of two different edges outside the vertices are crossings. -/
def Drawing.Transverse (D : Drawing l m n) : Prop :=
  ∀ e d, e ≠ d → ∀ s t : unitInterval, D.arc e s = D.arc d t → D.arc e s ∉ Set.range D.pos →
    CrossAt (extend (D.arc e)) (extend (D.arc d)) s t

/-- The number of unordered pairs of independent edges with an odd number of common points. -/
def Drawing.oddPairs (D : Drawing l m n) : ℕ :=
  (∑ e, ∑ d, if Independent e d ∧ (D.meetings e d).ncard % 2 = 1 then 1 else 0) / 2

end
end Harborth
