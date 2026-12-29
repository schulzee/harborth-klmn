import Published567CorridorJoinMinimum

/-! A minimizing drawing can have genuine transverse crossings:
near every nonvertex meeting both edge images agree with a pair of
straight crossing segments. The polygonal auxiliary drawing supplies
the incidence and multiplicity conditions via its unchanged meeting sets. -/
namespace Harborth.TripArc.Ordinary
variable {l m n : ℕ}

def StraightMeetings (D : Ordinary l m n) : Prop :=
  ∀ i j, i ≠ j → ∀ z ∈ D.meetings i j, D.Straight i j z

theorem attained_straight (l m n : ℕ) :
    ∃ D : Ordinary l m n, D.Reduced ∧ D.StraightMeetings ∧ D.cost = cr l m n := by
  obtain ⟨M,eq⟩ := (minimum_all l m n).1
  obtain ⟨D,_,le,lines,st⟩ := M.lines_le_cost
  have opt := le_antisymm (le.trans eq.le) D.cr_le_all
  obtain ⟨P,poly,_,cost,meet⟩ := polygonize_lines lines
  have no : ¬ P.Cheaper := by
    rintro ⟨R,_,lt⟩
    exact lt.not_ge ((cost.trans opt).le.trans R.cr_le_all)
  have red := P.reduced_of_no_cheaper poly no
  refine ⟨D,?_,st,opt⟩
  constructor
  · intro e d ne sep
    rw [← meet e d ne]
    exact red.clean e d ne sep
  · intro e d sep
    have ne : e ≠ d := by rintro rfl; exact sep.1 rfl
    rw [← meet e d ne]
    exact red.once e d sep

theorem minimum_straight (l m n : ℕ) :
    IsLeast {k : ℕ | ∃ D : Ordinary l m n, D.StraightMeetings ∧ D.cost = k} (cr l m n) := by
  obtain ⟨D,_,st,eq⟩ := attained_straight l m n
  refine ⟨⟨D,st,eq⟩,?_⟩
  rintro _ ⟨E,_,rfl⟩
  exact E.cr_le_all

#print axioms attained_straight
#print axioms minimum_straight
end Harborth.TripArc.Ordinary
