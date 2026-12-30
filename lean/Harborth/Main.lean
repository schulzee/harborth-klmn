import Harborth.Tables.Lower
import Harborth.Drawings.Table
import Harborth.UpperBound.Straight

/-!
# The main theorems, for all natural numbers `l`, `m`, `n`
(a) tables with (B1), (b) the crossing number over all drawings, over good drawings and over
straight-line drawings, (c) pairs of independent edges that cross an odd number of times,
(d) the bipartite case `l = 0`. Paper: `thm:main`, `cor:rect`, `cor:iocr`, `cor:bip`.
All definitions in these statements are in `Harborth/Statement.lean`.
-/
namespace Harborth
variable {l m n : ℕ}

/-- (a) Every table with (B1) on `K_{l,m,n}` has at least `H l m n` crossings. -/
theorem table_lower (B : Table l m n) : H l m n ≤ B.crossings :=
  B.lower

/-- (b) The crossing number of `K_{l,m,n}` is `H l m n`: the least number of crossings of a
drawing. -/
theorem crossing_number (l m n : ℕ) :
    IsLeast (Set.range (@Drawing.crossings l m n)) (H l m n) := by
  obtain ⟨D,_,_,h,_⟩ := straight_witness l m n
  refine ⟨⟨D,h⟩,?_⟩
  rintro _ ⟨D,rfl⟩
  exact (table_lower D.table).trans D.table_le

/-- (b) The least number of crossings of a good drawing of `K_{l,m,n}` is `H l m n`. -/
theorem crossing_number_good (l m n : ℕ) :
    IsLeast {k | ∃ D : Drawing l m n, D.Good ∧ D.crossings = k} (H l m n) := by
  obtain ⟨D,good,_,h,_⟩ := straight_witness l m n
  refine ⟨⟨D,good,h⟩,?_⟩
  rintro _ ⟨D,_,rfl⟩
  exact (crossing_number l m n).2 ⟨D,rfl⟩

/-- (b) The rectilinear crossing number of `K_{l,m,n}` is `H l m n`: the least number of
crossings of a straight-line drawing with the vertices in general position. -/
theorem rectilinear_crossing_number (l m n : ℕ) :
    IsLeast {k | ∃ f : Vertex l m n → Point, GeneralPosition f ∧ straightCrossings f = k}
      (H l m n) := by
  refine ⟨general_witness l m n,?_⟩
  rintro _ ⟨f,general,rfl⟩
  obtain ⟨D,h⟩ := drawing_of_general general
  exact h ▸ (crossing_number l m n).2 ⟨D,rfl⟩

/-- (c) The independent odd crossing number of `K_{l,m,n}` is `H l m n`: the least number of
pairs of independent edges that cross an odd number of times, over all drawings in which the
edges cross at each common point outside the vertices. -/
theorem odd_crossing_number (l m n : ℕ) :
    IsLeast {k | ∃ D : Drawing l m n, D.Transverse ∧ D.oddPairs = k} (H l m n) := by
  obtain ⟨D,_,transverse,_,h⟩ := straight_witness l m n
  refine ⟨⟨D,transverse,h⟩,?_⟩
  rintro _ ⟨D,transverse,rfl⟩
  exact (table_lower D.table).trans_eq (D.table_odd transverse)

/-! ## (d) Bipartite graphs: `K_{m,n}` is `K_{0,m,n}`, and `H 0 m n = Z m n` -/

/-- Harborth's number with an empty first part is Zarankiewicz's number. -/
theorem H_zero (m n : ℕ) : H 0 m n = Z m n := by
  simp [H,Z,z]

theorem bipartite_table_lower (B : Table 0 m n) : Z m n ≤ B.crossings :=
  H_zero m n ▸ table_lower B

/-- Zarankiewicz's formula: the crossing number of `K_{m,n}` is `Z m n`. -/
theorem bipartite_crossing_number (m n : ℕ) :
    IsLeast (Set.range (@Drawing.crossings 0 m n)) (Z m n) :=
  H_zero m n ▸ crossing_number 0 m n

theorem bipartite_crossing_number_good (m n : ℕ) :
    IsLeast {k | ∃ D : Drawing 0 m n, D.Good ∧ D.crossings = k} (Z m n) :=
  H_zero m n ▸ crossing_number_good 0 m n

theorem bipartite_rectilinear_crossing_number (m n : ℕ) :
    IsLeast {k | ∃ f : Vertex 0 m n → Point, GeneralPosition f ∧ straightCrossings f = k}
      (Z m n) :=
  H_zero m n ▸ rectilinear_crossing_number 0 m n

theorem bipartite_odd_crossing_number (m n : ℕ) :
    IsLeast {k | ∃ D : Drawing 0 m n, D.Transverse ∧ D.oddPairs = k} (Z m n) :=
  H_zero m n ▸ odd_crossing_number 0 m n

end Harborth

/-! ## The axioms: only `propext`, `Classical.choice` and `Quot.sound` -/

#print axioms Harborth.table_lower
#print axioms Harborth.crossing_number
#print axioms Harborth.crossing_number_good
#print axioms Harborth.rectilinear_crossing_number
#print axioms Harborth.odd_crossing_number
#print axioms Harborth.H_zero
#print axioms Harborth.bipartite_table_lower
#print axioms Harborth.bipartite_crossing_number
#print axioms Harborth.bipartite_crossing_number_good
#print axioms Harborth.bipartite_rectilinear_crossing_number
#print axioms Harborth.bipartite_odd_crossing_number
