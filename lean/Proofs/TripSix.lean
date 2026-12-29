import TripGridFamilies
import SpokeExtractMain

namespace Harborth.TripArc
open Harborth.MainConjecture Harborth.BasePaper.Pencil Harborth.BasePaper.Spoke

theorem extraction : Extracts := by
  intro a d h L _ hd w
  obtain ⟨D,F,m,n,sy,_,van,data⟩ := w
  let i : Fin (2*a+1) := ⟨0,by omega⟩
  let j : Fin (2*d) := ⟨0,by omega⟩
  obtain ⟨C,nz,mem⟩ := Extract.nonzero_grid data sy van i j
  refine ⟨D,i,j,fun z => nz ?_⟩
  change C ∈ actualSpace D i j L at mem
  rw [z] at mem
  exact mem

theorem exact_through_six {l m n : ℕ} (h : min l (min m n) ≤ 6) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n :=
  Low.through_six extraction h

theorem k5mn (m n : ℕ) :
    cr 5 m n = H 5 m n ∧ Upper.rectilinear 5 m n = H 5 m n :=
  exact_through_six (by omega)

theorem k6mn (m n : ℕ) :
    cr 6 m n = H 6 m n ∧ Upper.rectilinear 6 m n = H 6 m n :=
  exact_through_six (by omega)

theorem harborth_of_higher (hi : Low.Higher) (l m n : ℕ) :
    cr l m n = H l m n ∧ Upper.rectilinear l m n = H l m n := by
  by_cases small : min l (min m n) ≤ 6
  · exact exact_through_six small
  exact harborth_of_condition (Low.all_condition extraction hi) (by omega) (by omega) (by omega)

#print axioms extraction
#print axioms exact_through_six
#print axioms k5mn
#print axioms k6mn
#print axioms harborth_of_higher
end Harborth.TripArc
