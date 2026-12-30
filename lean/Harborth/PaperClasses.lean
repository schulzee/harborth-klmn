import Harborth.Main

/-!
# The minima in the exact classes of drawings of the paper
In the paper two edges cross transversally at each common point outside the vertices, and a straight-line
drawing may have three vertices on a line (`def:draw`, `cor:rect`). The theorems of `Main.lean` use a larger class
of drawings and a smaller class of straight-line drawings. Here the same values are proved in the classes of the paper.
-/
namespace Harborth.PaperClasses
variable {l m n : ℕ}

/-- Each edge is the straight segment between its ends. No condition on the position of the vertices. -/
def StraightImage (D : Drawing l m n) :=
  ∀ e, Set.range (D.arc e) =
    Set.range (fun t : unitInterval => line (D.pos (ends e).1) (D.pos (ends e).2) t)

/-- The minimum is `H l m n` in each class of drawings that contains all good transverse straight-line drawings. -/
theorem intermediate (P : Drawing l m n → Prop)
    (incl : ∀ D : Drawing l m n, D.Good → D.Transverse → StraightImage D → P D) :
    IsLeast {k | ∃ D : Drawing l m n, P D ∧ D.crossings = k} (H l m n) := by
  obtain ⟨f,hf,hg,h⟩ := Upper.witness l m n
  refine ⟨⟨Straight.straight hf hg, incl _ (Straight.straight_good hf hg)
    (Straight.straight_transverse hf hg) (fun _ => rfl),
    (Straight.straight_crossings hf hg).trans h⟩,?_⟩
  rintro _ ⟨D,_,rfl⟩
  exact (crossing_number l m n).2 ⟨D,rfl⟩

/-- The crossing number over the drawings of the paper. -/
theorem crossing_number_transverse (l m n : ℕ) :
    IsLeast {k | ∃ D : Drawing l m n, D.Transverse ∧ D.crossings = k} (H l m n) :=
  intermediate (fun D => D.Transverse) (fun _ _ t _ => t)

/-- The same for good drawings. -/
theorem crossing_number_good_transverse (l m n : ℕ) :
    IsLeast {k | ∃ D : Drawing l m n, (D.Good ∧ D.Transverse) ∧ D.crossings = k} (H l m n) :=
  intermediate (fun D => D.Good ∧ D.Transverse) (fun _ g t _ => ⟨g,t⟩)

/-- The rectilinear crossing number; three vertices may be on a line. -/
theorem crossing_number_straight (l m n : ℕ) :
    IsLeast {k | ∃ D : Drawing l m n, (D.Transverse ∧ StraightImage D) ∧
      D.crossings = k} (H l m n) :=
  intermediate (fun D => D.Transverse ∧ StraightImage D) (fun _ _ t s => ⟨t,s⟩)

/-- The rectilinear crossing number of `K_{m,n}`. -/
theorem bipartite_crossing_number_straight (m n : ℕ) :
    IsLeast {k | ∃ D : Drawing 0 m n, (D.Transverse ∧ StraightImage D) ∧
      D.crossings = k} (Z m n) := H_zero m n ▸ crossing_number_straight 0 m n

/-- Zarankiewicz's formula over the drawings of the paper. -/
theorem bipartite_crossing_number_transverse (m n : ℕ) :
    IsLeast {k | ∃ D : Drawing 0 m n, D.Transverse ∧ D.crossings = k} (Z m n) :=
  H_zero m n ▸ crossing_number_transverse 0 m n

/-- The same for good drawings. -/
theorem bipartite_crossing_number_good_transverse (m n : ℕ) :
    IsLeast {k | ∃ D : Drawing 0 m n, (D.Good ∧ D.Transverse) ∧ D.crossings = k} (Z m n) :=
  H_zero m n ▸ crossing_number_good_transverse 0 m n

#print axioms bipartite_crossing_number_transverse
#print axioms bipartite_crossing_number_good_transverse
#print axioms crossing_number_transverse
#print axioms crossing_number_good_transverse
#print axioms crossing_number_straight
#print axioms bipartite_crossing_number_straight
end Harborth.PaperClasses
