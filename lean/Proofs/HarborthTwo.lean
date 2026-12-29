import KTwoDrawing

/-!
The K₂,m,n theorem in the regular polygonal drawing convention.
All points are real. The auxiliary sweep direction is fixed. The lower
bound also holds if independent edges have repeated proper crossings.
No assumption about the Zarankiewicz conjecture or about a pairing occurs.
-/
namespace Harborth.Two
open Harborth.MainConjecture Harborth.Upper Harborth.Two.GridModel
noncomputable section
variable {m n : ℕ}

/-- Minimum over regular polygonal drawings with simple pairwise contacts.
See Polygonal for the local nondegeneracy and star conventions. -/
def cr (m n : ℕ) : ℕ :=
  sInf {k | ∃ P : Polygonal m n, P.Good ∧ P.allCrossings = k}

/-- A larger class in which independent edges may cross repeatedly. -/
def relaxedCr (m n : ℕ) : ℕ :=
  sInf {k | ∃ P : Polygonal m n, P.allCrossings = k}

theorem attained (m n : ℕ) :
    ∃ P : Polygonal m n, P.Good ∧ P.allCrossings = H 2 m n := by
  obtain ⟨f,hf,_,hx,eq⟩ := witnessX 2 m n
  have h := Polygonal.good_straight hf hx
  exact ⟨_, h, ((Polygonal.good_count _ h).trans (Polygonal.straight_count hf hx)).trans eq⟩

theorem ordinary (hm : 0 < m) (hn : 0 < n) :
    cr m n = H 2 m n ∧ relaxedCr m n = H 2 m n := by
  obtain ⟨P,g,h⟩ := attained m n
  constructor
  · apply IsLeast.csInf_eq
    exact ⟨⟨P,g,h⟩,by rintro k ⟨D,_,rfl⟩; exact D.lower_all hm hn⟩
  · apply IsLeast.csInf_eq
    exact ⟨⟨P,h⟩,by rintro k ⟨D,rfl⟩; exact D.lower_all hm hn⟩

theorem straight_lower (hm : 0 < m) (hn : 0 < n) {f : Place 2 m n} (hf : Valid f) :
    H 2 m n ≤ crossings f := by
  obtain ⟨g,hg,_,hx,eq⟩ := perturbCrossings hf
  rw [← eq, ← Polygonal.straight_count hg hx]
  exact Polygonal.lower _ hm hn

theorem straight (hm : 0 < m) (hn : 0 < n) : rectilinear 2 m n = H 2 m n := by
  apply IsLeast.csInf_eq
  exact ⟨witness 2 m n,by rintro k ⟨f,hf,_,rfl⟩; exact straight_lower hm hn hf⟩

theorem k2mn (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    cr m n = H 2 m n ∧ rectilinear 2 m n = H 2 m n ∧
    H 2 m n = Z (m+2) (n+2) - m*n :=
  ⟨(ordinary hm hn).1, straight hm hn, (dimS_two_eq_H_nat m n).2.symm⟩

#print axioms attained
#print axioms ordinary
#print axioms straight
#print axioms k2mn
end
end Harborth.Two
